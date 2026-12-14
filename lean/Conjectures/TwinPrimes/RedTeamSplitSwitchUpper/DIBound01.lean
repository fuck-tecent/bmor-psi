import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBilin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBound00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DICProfile00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIFamily00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DILimits00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean03
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMellin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMellin01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIProbe00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.NativeColumnTrace
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform DIBilinear DoubleHeight HolomorphicPoincare

open scoped Topology

set_option maxHeartbeats 1200000 in
theorem mixedMaass_eq_profile_of_support {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hsupportm : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
      (bandRadialCoefficient (Nat.mul_pos hu hv) T (m : ℤ) (by exact_mod_cast hm.ne')),
        r.val ∈ Icc (3 / 16) T)
    (hsupportn : ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos hu hv) T)
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
      (bandRadialCoefficient (Nat.mul_pos hu hv) T (n : ℤ) (by exact_mod_cast hn.ne')),
        r.val ∈ Icc (3 / 16) T) :
    sameSignMixedMaassBandPairing w hu hv T g n m hn hm =
      inner ℂ
        (CuspTransport.unitary w hu
          (bandRadialCoefficient (Nat.mul_pos hu hv) T (m : ℤ) (by exact_mod_cast hm.ne')))
        (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) T)
          (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) T)
          (CorrectedBound.completeSameSignProfile (Nat.mul_pos hu hv) T g hY)
          (bandRadialCoefficient (Nat.mul_pos hu hv) T (n : ℤ) (by exact_mod_cast hn.ne'))) := by
  let hN := Nat.mul_pos hu hv
  let x := CuspTransport.unitary w hu
    (bandRadialCoefficient hN T (m : ℤ) (by exact_mod_cast hm.ne'))
  let y := bandRadialCoefficient hN T (n : ℤ) (by exact_mod_cast hn.ne')
  let f := CorrectedBound.completeSameSignProfile hN T g hY
  refine Eq.trans ?_ (complexContinuousCalculus_pairing_spectrum (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) f x y).symm
  refine spectrumMatrixSpectralIntegral_congr_ae_pair (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) (fun t => sameSignPositiveMultiplier g t.val) f x y ?_ ?_
  · have he := band_scalarMeasure_unitary w hu hv T (bandLaplacian_isSelfAdjoint hN T)
      _ (bandRadialCoefficient_projection hN T (m : ℤ) (by exact_mod_cast hm.ne'))
    change scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (CuspTransport.unitary w hu
          (bandRadialCoefficient hN T (m : ℤ) (by exact_mod_cast hm.ne'))) =
      scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandRadialCoefficient hN T (m : ℤ) (by exact_mod_cast hm.ne')) at he
    dsimp only [x]
    rw [he]
    filter_upwards [hsupportm] with r hr
    exact (CorrectedBound.completeSameSignProfile_eq_bandProfile hN T g hY r hr).symm
  · filter_upwards [hsupportn] with r hr
    exact (CorrectedBound.completeSameSignProfile_eq_bandProfile hN T g hY r hr).symm

set_option maxHeartbeats 1200000 in
theorem band_sameSign_mixed_columns_trace_of_support {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (hsupportI : ∀ (T : ℝ) (m : ℕ) (hmI : m ∈ I),
      ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) T)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) T)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) T (m : ℤ)
          (by exact_mod_cast (hm m hmI).ne')), r.val ∈ Icc (3 / 16) T)
    (hsupportJ : ∀ (T : ℝ) (n : ℕ) (hnJ : n ∈ J),
      ∀ᵐ r ∂scalarMeasure (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) T)
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) T)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) T (n : ℤ)
          (by exact_mod_cast (hn n hnJ).ne')), r.val ∈ Icc (3 / 16) T) :
    Tendsto (fun j : ℕ => mixedHolomorphicPairing w (by omega : 0 < u) g I J a b -
      inner ℂ
        (CuspTransport.unitary w (by omega : 0 < u)
          (natBandColumn (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) I a))
        (complexContinuousCalculus
          (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
          (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
          (CorrectedBound.completeSameSignProfile
            (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) g hY)
          (natBandColumn (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) J b))) atTop
      (𝓝 (sameSignMixedGeometry (by omega : 0 < u) hv I J a b hm hn g
        (zero_lt_one.trans_le hY))) := by
  let hu0 : 0 < u := by omega
  let hN := Nat.mul_pos hu0 hv
  let f (j : ℕ) (m : I) (n : J) : ℂ := (star (a m) * b n) *
    (mixedNeumannHolomorphicSpectrum w hu0 g n m -
      sameSignMixedMaassBandPairing w hu0 hv (j : ℝ) g n m (hn n n.property) (hm m m.property))
  have ht : Tendsto (fun j => ∑ m : I, ∑ n : J, f j m n) atTop
      (𝓝 (sameSignMixedGeometry hu0 hv I J a b hm hn g (zero_lt_one.trans_le hY))) := by
    apply tendsto_finsetSum
    intro m _
    apply tendsto_finsetSum
    intro n _
    exact (nAtive_sameSign_mixed_trace w hu hv (hn n n.property) (hm m m.property)
      g hY).const_mul _
  have he (j : ℕ) : mixedHolomorphicPairing w hu0 g I J a b -
      inner ℂ (CuspTransport.unitary w hu0 (natBandColumn hN (j : ℝ) I a))
        (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
          (bandLaplacian_isSelfAdjoint hN (j : ℝ))
          (CorrectedBound.completeSameSignProfile hN (j : ℝ) g hY)
          (natBandColumn hN (j : ℝ) J b)) =
      ∑ m : I, ∑ n : J, f j m n := by
    rw [natBandColumn_eq_radial_sum hN _ I a hm, natBandColumn_eq_radial_sum hN _ J b hn]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold mixedHolomorphicPairing
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [f]
    rw [mixedMaass_eq_profile_of_support w hu0 hv (j : ℝ)
      (hn n n.property) (hm m m.property) g hY
      (hsupportI (j : ℝ) m m.property) (hsupportJ (j : ℝ) n n.property)]
    simp only [starRingEnd_apply]
    ring
  simpa only [← he] using ht

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.SelbergInput
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform DIBilinear DIAverage

open scoped ComplexConjugate Topology

set_option maxHeartbeats 1200000 in
theorem bandRadialCoefficient_selberg_support {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) :
    ∀ᵐ r : spectrum ℝ (bandLaplacian hN T)
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandRadialCoefficient hN T n hn), r.val ∈ Icc (3 / 16) T := by
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by
    intro k hk
    exact (Finset.mem_singleton.mp hk) ▸ hn
  have hh := Selberg.bandCoefficientVector_selberg_support hN T {n} (fun _ => 1) hnI
  rwa [bandCoefficientVector_singleton hN T n hn hnI] at hh

set_option maxHeartbeats 1200000 in
theorem family_cauchy {U V P Q Cgeo D Y d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T) :
    ‖mixedFamily D T I J a b hn0 hm0 g hY same‖ ≤
      (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
        classicalGain (U * V) V Cgeo) *
      Real.sqrt (2 * D ^ 2 * U *
        ∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a hn0 q) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) *
        ∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) :=
  family_cauchy_of_support hU hV hP hQ hD hd I J a b hn0 hm0 g hY hg hscale hnP hmQ
    same T hT
    (fun q => Selberg.bandCoefficientVector_selberg_support
      (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q))
      T I (fun n => conj (a n)) hn0)
    (fun q => Selberg.bandCoefficientVector_selberg_support
      (Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)) T J (b q) hm0)

set_option maxHeartbeats 1200000 in
theorem band_sameSign_mixed_columns_trace {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ => mixedHolomorphicPairing w (by omega : 0 < u) g I J a b -
      inner ℂ
        (CuspTransport.unitary w (by omega : 0 < u)
          (natBandColumn (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) I a))
        (complexContinuousCalculus
          (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
          (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
          (CorrectedBound.completeSameSignProfile
            (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) g hY)
          (natBandColumn (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) J b))) atTop
      (𝓝 (sameSignMixedGeometry (by omega : 0 < u) hv I J a b hm hn g
        (zero_lt_one.trans_le hY))) :=
  band_sameSign_mixed_columns_trace_of_support w hu hv I J a b hm hn g hY
    (fun T m hmI => bandRadialCoefficient_selberg_support
      (Nat.mul_pos (by omega : 0 < u) hv) T (m : ℤ) (by exact_mod_cast (hm m hmI).ne'))
    (fun T n hnJ => bandRadialCoefficient_selberg_support
      (Nat.mul_pos (by omega : 0 < u) hv) T (n : ℤ) (by exact_mod_cast (hn n hnJ).ne'))

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.GeometryTrace
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform DIBilinear DIAverage DoubleHeight

open scoped ComplexConjugate Topology

set_option maxHeartbeats 1200000 in
theorem sameSign_coprime_trace {U V D Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : coprimeDyadicPairs U V → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ =>
      sameSignHolomorphicFamily hU hV (coprimeDyadicPairs U V) coprimeNormalizer
        D I J a b g -
      mixedFamily D (j : ℝ) (natCarrier I) (natCarrier J) (natCoefficient a)
        (fun q => natCoefficient (b q)) (natCarrier_nonzero I hm) (natCarrier_nonzero J hn)
        g hY true) atTop
      (𝓝 (sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D I J a b hm hn
        g (zero_lt_one.trans_le hY))) := by
  have ht (q : coprimeDyadicPairs U V) :
      Tendsto (fun j : ℕ =>
        sameSignHolomorphicTerm hU hV (coprimeDyadicPairs U V) coprimeNormalizer I J a b g q -
        CorrectedBound.mixedBandPairing (coprimeNormalizer q)
          (coprimePair_left_pos q) (coprimePair_right_pos q) (j : ℝ) (g q) hY
          (natCarrier I) (natCarrier J) (natCoefficient a) (natCoefficient (b q))
          (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) true) atTop
        (𝓝 (sameSignSubfamilyPhysicalTerm hU hV (coprimeDyadicPairs U V) I J a b
          hm hn g (zero_lt_one.trans_le hY) q)) := by
    let : NeZero (q.val.val.1 * q.val.val.2) :=
      ⟨(Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)).ne'⟩
    have hu := dyadicPairWindow_left_gt_one hU hV.le q.val
    have hh := CorrectedBound.band_sameSign_mixed_columns_trace (coprimeNormalizer q)
      hu (coprimePair_right_pos q) I J (fun n => conj (a n)) (b q) hm hn (g q) hY
    simp_rw [natBandColumn_eq _ _ I (fun n => conj (a n)) hm,
      natBandColumn_eq _ _ J (b q) hn, natCoefficient_conj] at hh
    simpa only [sameSignHolomorphicTerm, CorrectedBound.mixedBandPairing, bandProfile,
      ite_true, sameSignSubfamilyPhysicalTerm] using hh
  have hs : Tendsto (fun j : ℕ => ∑ q : coprimeDyadicPairs U V,
      ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        (sameSignHolomorphicTerm hU hV (coprimeDyadicPairs U V) coprimeNormalizer I J a b g q -
          CorrectedBound.mixedBandPairing (coprimeNormalizer q)
            (coprimePair_left_pos q) (coprimePair_right_pos q) (j : ℝ) (g q) hY
            (natCarrier I) (natCarrier J) (natCoefficient a) (natCoefficient (b q))
            (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) true)) atTop
      (𝓝 (sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D I J a b hm hn
        g (zero_lt_one.trans_le hY))) := by
    apply tendsto_finsetSum
    intro q _
    exact (ht q).const_mul _
  simpa only [mul_sub, Finset.sum_sub_distrib, sameSignHolomorphicFamily, mixedFamily] using hs

set_option maxHeartbeats 1200000 in
theorem opposite_coprime_trace {U V D Y : ℝ} (hU : 1 < U) (hV : 0 < V)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y) :
    Tendsto (fun j : ℕ =>
      mixedFamily D (j : ℝ) I J a b (fun m hmI => ne_of_lt (hm m hmI))
        (fun n hnJ => ne_of_gt (hn n hnJ)) g hY false) atTop
      (𝓝 (∑ q : coprimeDyadicPairs U V,
        ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
          g (zero_lt_one.trans_le hY) q)) := by
  unfold mixedFamily
  apply tendsto_finsetSum
  intro q _
  have hu := dyadicPairWindow_left_gt_one hU hV.le q.val
  have hh := band_opposite_mixed_bilinear_trace (coprimeNormalizer q) hu
    (coprimePair_right_pos q) I J (fun n => conj (a n)) (b q) hm hn (g q)
      (zero_lt_one.trans_le hY)
  have hht := hh.const_mul (Complex.ofReal (D * Real.sqrt (q.val.val.1 : ℝ)))
  simpa only [CorrectedBound.mixedBandPairing, bandProfile, Bool.false_eq_true,
    ite_false, subfamilyOppositeGeometry] using hht

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.GeometryBound
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralProbe BesselTransform
  DIBilinear DIAverage

open scoped ComplexConjugate Topology

set_option maxHeartbeats 1200000 in
def spectralFamilyBudget (U V Q Cgeo D Y d A E : ℝ) : ℝ :=
  (2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
    classicalGain (U * V) V Cgeo) * Real.sqrt (2 * D ^ 2 * U * A) *
      Real.sqrt ((Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * E)

set_option maxHeartbeats 1200000 in
theorem sameSign_coprime_geometry_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℕ) (a : ℕ → ℂ) (b : coprimeDyadicPairs U V → ℕ → ℂ)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q)
    (hA : (∑ n ∈ I, ‖a n‖ ^ 2) ≤ 2 * P) :
    ‖sameSignSubfamilyGeometry hU hV (coprimeDyadicPairs U V) D I J a b hm hn
      g (zero_lt_one.trans_le hY)‖ ≤
      1600 * d * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) +
      spectralFamilyBudget U V Q Cgeo D Y d
        (∑ q : coprimeDyadicPairs U V,
          firstFamilyEnergy P ((U * V) ^ 2 / P) (natCarrier I) (natCoefficient a)
            (natCarrier_nonzero I hm) q)
        (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  have hholo := sameSignHolomorphicFamily_bound hU hV hP hQ hD hd
    (coprimeDyadicPairs U V) coprimeNormalizer I J a b hm hn g hg hmP hnQ hA
  apply le_of_tendsto (sameSign_coprime_trace hU hV I J a b hm hn g hY).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 / 4 : ℝ) ≤ j := by
    have hh : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  have hs := family_cauchy (zero_lt_one.trans hU) hV hP hQ hD hd
    (natCarrier I) (natCarrier J) (natCoefficient a) (fun q => natCoefficient (b q))
    (natCarrier_nonzero I hm) (natCarrier_nonzero J hn) g hY hg hscale
    (natCarrier_length I hmP) (natCarrier_length J hnQ) true (j : ℝ) hjR
  simp only [natCoefficient_energy] at hs
  exact (norm_sub_le _ _).trans (add_le_add hholo hs)

set_option maxHeartbeats 1200000 in
theorem opposite_coprime_geometry_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q) :
    ‖∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
        g (zero_lt_one.trans_le hY) q‖ ≤
      spectralFamilyBudget U V Q Cgeo D Y d
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a
          (fun m hmI => ne_of_lt (hm m hmI)) q)
        (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  apply le_of_tendsto (opposite_coprime_trace hU hV I J a b hm hn g hY).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  exact family_cauchy (zero_lt_one.trans hU) hV hP hQ hD hd I J a b
    (fun m hmI => ne_of_lt (hm m hmI)) (fun n hnJ => ne_of_gt (hn n hnJ))
    g hY hg hscale hnP hmQ false (j : ℝ) (by linarith)

set_option maxHeartbeats 1200000 in
theorem opposite_coprime_raw_geometry_bound {U V P Q Cgeo D Y d : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q))
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q) :
    ‖∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
        g (zero_lt_one.trans_le hY) q‖ ≤
      2 * spectralFamilyBudget U V Q Cgeo D Y d
        (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P ((U * V) ^ 2 / P) I a
          (fun m hmI => ne_of_lt (hm m hmI)) q)
        (∑ q : coprimeDyadicPairs U V, ∑ n ∈ J, ‖b q n‖ ^ 2) := by
  let z : ℂ := ∑ q : coprimeDyadicPairs U V,
    ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
      subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
        g (zero_lt_one.trans_le hY) q
  have hr : (∑ q : coprimeDyadicPairs U V,
      ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
        subfamilyOppositeRawGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
          g (zero_lt_one.trans_le hY) q) = (Real.pi / 2 : ℝ) • z := by
    unfold subfamilyOppositeRawGeometry z subfamilyOppositeGeometry
    simp_rw [mixedOppositeRawGeometry_eq]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [Complex.real_smul]
    ring
  rw [hr, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four] : Real.pi / 2 ≤ 2)
    (norm_nonneg z)).trans (mul_le_mul_of_nonneg_left
      (opposite_coprime_geometry_bound hU hV hP hQ hD hd I J a b hm hn g hY hg
        hscale hnP hmQ) (by norm_num))

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.Zero
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset PairPrimeMoment

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
theorem signed_zero_norm_sq_le (r : ℕ) {D C U V W : ℝ}
    (hD : 0 ≤ D) (hC : 0 < C) (hU : 1 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (Us Vs Cs : Finset ℕ+) (Ws : Finset ℤ)
    (hUs : ∀ u ∈ Us, (u : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 4 * V)
    (hzero : ∀ w ∈ Ws, w ≠ 0)
    (hWs : ∀ w ∈ Ws, (w.natAbs : ℝ) ≤ W)
    (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs Ws Cs B 0‖ ^ 2 ≤
      160000 * D ^ 2 * U * W * (1 + Real.log W) ^ 3 *
        (1 + Real.log (4 * V)) ^ 3 * DITail.coefficientMass Us Vs Ws B := by
  let A := 80000 * D ^ 2 * W * (1 + Real.log W) ^ 3 *
    (1 + Real.log (4 * V)) ^ 3
  have hA : 0 ≤ A := by
    have hwlog := Real.log_nonneg hW
    have hvlog := Real.log_nonneg (show 1 ≤ 4 * V by linarith)
    dsimp only [A]
    positivity
  let F := fun u : ℕ+ =>
    DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C {u} Vs Ws Cs (fun _ v w => B u v w) 0
  have hper (u : ℕ+) : ‖F u‖ ^ 2 ≤
      A * (∑ v ∈ Vs, ∑ w ∈ Ws, ‖B u v w‖ ^ 2) :=
    secondZero_block_norm_sq_le r hD hC hV hW u Vs Ws Cs hVs hzero hWs (B u)
  have he : DIPoisson.blockFrequency (DICutoff.schwartzPhi r)
      (DICutoff.schwartzPhi r) D C Us Vs Ws Cs B 0 = ∑ u ∈ Us, F u := by
    simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product,
      sum_singleton, F]
  have hcard : (Us.card : ℝ) ≤ 2 * U :=
    DIZeroFrequency.card_pnat_le Us (by linarith) hUs
  have hsum : (∑ u ∈ Us, ‖F u‖ ^ 2) ≤
      ∑ u ∈ Us, A * (∑ v ∈ Vs, ∑ w ∈ Ws, ‖B u v w‖ ^ 2) :=
    sum_le_sum fun u _ => hper u
  rw [he]
  calc
    _ ≤ (Us.card : ℝ) * ∑ u ∈ Us, ‖F u‖ ^ 2 := norm_sum_sq_le_card_energy Us F
    _ ≤ (2 * U) * ∑ u ∈ Us,
        A * (∑ v ∈ Vs, ∑ w ∈ Ws, ‖B u v w‖ ^ 2) :=
      mul_le_mul hcard hsum
        (sum_nonneg fun _ _ => sq_nonneg _) (by linarith)
    _ = _ := by
      rw [← mul_sum]
      unfold DITail.coefficientMass
      dsimp only [A]
      ring

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.AveragedEnergy
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open MeasureTheory Finset Set MaassPoincare KuznetsovRadial SpectralProbe DIAverage DIBilinear
  PairPrimeMoment

set_option maxHeartbeats 2600000 in
theorem coprimeDyadicPairs_card {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ((coprimeDyadicPairs U V).card : ℝ) ≤ 4 * U * V := by
  have hc : (coprimeDyadicPairs U V).card ≤ (dyadicPairWindow U V).card := by
    simpa only [coprimeDyadicPairs, card_univ, Fintype.card_coe] using
      (card_filter_le (univ : Finset (dyadicPairWindow U V))
        (fun q => q.val.1.Coprime q.val.2))
  exact (Nat.cast_le.mpr hc).trans (dyadicPairWindow_card hU hV)

set_option maxHeartbeats 2600000 in
theorem firstFamilyEnergy_sum_le {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hA : (∑ n ∈ I, ‖a n‖ ^ 2) ≤ 2 * P)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V, firstFamilyEnergy P Z I a hn0 q) ≤
      8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P +
      F * (IntervalMean.mean (U * V) Z I a hn0 +
        IntervalMean.mean (2 * (U * V)) Z I a hn0 +
          IntervalMean.mean (4 * (U * V)) Z I a hn0) := by
  have hregular :
      (∑ q : coprimeDyadicPairs U V,
        Real.exp 301000 * (1 + P / (q.val.val.1 * q.val.val.2 : ℕ)) *
          (∑ n ∈ I, ‖a n‖ ^ 2)) ≤
      8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P := by
    have hper (q : coprimeDyadicPairs U V) :
        Real.exp 301000 * (1 + P / (q.val.val.1 * q.val.val.2 : ℕ)) *
          (∑ n ∈ I, ‖a n‖ ^ 2) ≤
        Real.exp 301000 * (1 + P / (U * V)) * (2 * P) := by
      have hb := dyadicPairWindow_bounds hU.le hV.le q.val
      have hlevel : U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ) := by
        rw [Nat.cast_mul]
        exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU.trans_le hb.1.1).le
      have hratio := div_le_div_of_nonneg_left hP.le (mul_pos hU hV) hlevel
      have hN0 : (0 : ℝ) < (q.val.val.1 * q.val.val.2 : ℕ) := by
        exact_mod_cast Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hratio) (Real.exp_pos _).le)
        hA (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    calc
      _ ≤ ∑ _q : coprimeDyadicPairs U V,
          Real.exp 301000 * (1 + P / (U * V)) * (2 * P) :=
        sum_le_sum fun q _ => hper q
      _ = ((coprimeDyadicPairs U V).card : ℝ) *
          (Real.exp 301000 * (1 + P / (U * V)) * (2 * P)) := by
        simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ (4 * U * V) * (Real.exp 301000 * (1 + P / (U * V)) * (2 * P)) :=
        mul_le_mul_of_nonneg_right (coprimeDyadicPairs_card hU.le hV.le) (by positivity)
      _ = _ := by ring
  have hmass := product_surfaceMass_le hU hV hZ.le I a hn0 hF hdiv
  simpa only [firstFamilyEnergy, sum_add_distrib] using! add_le_add hregular hmass

set_option maxHeartbeats 2600000 in
theorem phase_firstFamilyEnergy_sum_le {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z I
        (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
        hn0 q) ≤
      8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P +
      F * MellinBudget.abelCost ξ *
        (IntervalMean.intervalSup (U * V) Z P hZ +
          IntervalMean.intervalSup (2 * (U * V)) Z P hZ +
            IntervalMean.intervalSup (4 * (U * V)) Z P hZ) := by
  have hA :
      (∑ n ∈ I,
        ‖geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)‖ ^ 2) ≤
      2 * P := by
    simpa only [geometricMellinPhase_norm, one_pow, sum_const, nsmul_eq_mul, mul_one] using hcard
  have hh := firstFamilyEnergy_sum_le hU hV hP hZ hF I _ hn0 hA hdiv
  have h₁ := MellinBudget.source_firstColumn_mean_bound (U * V) Z hZ hP hI hIP hn0 ξ
  have h₂ := MellinBudget.source_firstColumn_mean_bound (2 * (U * V)) Z hZ hP hI hIP hn0 ξ
  have h₃ := MellinBudget.source_firstColumn_mean_bound (4 * (U * V)) Z hZ hP hI hIP hn0 ξ
  apply hh.trans
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hF
  convert add_le_add_left hsum
    (8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P) using 1 <;> ring

set_option maxHeartbeats 2600000 in
theorem negative_phase_firstFamilyEnergy_sum_le {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (I.image (fun n => -n))
        (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
        (SpectralProbe.Conjugation.negate_nonzero I hn0) q) ≤
      8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P +
      F * MellinBudget.abelCost ξ *
        (IntervalMean.intervalSup (U * V) Z P hZ +
          IntervalMean.intervalSup (2 * (U * V)) Z P hZ +
            IntervalMean.intervalSup (4 * (U * V)) Z P hZ) := by
  have hcardNeg : ((I.image (fun n => -n)).card : ℝ) ≤ 2 * P :=
    (Nat.cast_le.mpr (card_image_le : (I.image (fun n => -n)).card ≤ I.card)).trans hcard
  have hA :
      (∑ n ∈ I.image (fun n => -n),
        ‖geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)‖ ^ 2) ≤
      2 * P := by
    simpa only [geometricMellinPhase_norm, one_pow, sum_const, nsmul_eq_mul, mul_one] using hcardNeg
  have hh := firstFamilyEnergy_sum_le hU hV hP hZ hF (I.image (fun n => -n)) _
    (SpectralProbe.Conjugation.negate_nonzero I hn0) hA hdiv
  have h₁ := MellinBudget.source_negative_firstColumn_mean_bound
    (U * V) Z hZ hP hI hIP hn0 ξ
  have h₂ := MellinBudget.source_negative_firstColumn_mean_bound
    (2 * (U * V)) Z hZ hP hI hIP hn0 ξ
  have h₃ := MellinBudget.source_negative_firstColumn_mean_bound
    (4 * (U * V)) Z hZ hP hI hIP hn0 ξ
  apply hh.trans
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) hF
  convert add_le_add_left hsum
    (8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P) using 1 <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.AveragedMass
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset SpectralProbe PairPrimeMoment DIAverage

set_option maxHeartbeats 2600000 in
def firstMassBudget (U V P Z F : ℝ) (hZ : 0 < Z) : ℝ :=
  8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P +
    F * (IntervalMean.intervalSup (U * V) Z P hZ +
      IntervalMean.intervalSup (2 * (U * V)) Z P hZ +
        IntervalMean.intervalSup (4 * (U * V)) Z P hZ)

set_option maxHeartbeats 2600000 in
theorem firstMassBudget_nonneg {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F) :
    0 ≤ firstMassBudget U V P Z F hZ := by
  exact add_nonneg (by positivity)
    (mul_nonneg hF (add_nonneg
      (add_nonneg (IntervalMean.intervalSup_nonneg _ _ _ hZ)
        (IntervalMean.intervalSup_nonneg _ _ _ hZ))
      (IntervalMean.intervalSup_nonneg _ _ _ hZ)))

set_option maxHeartbeats 2600000 in
theorem one_le_abelCost (ξ : ℂ) : 1 ≤ MellinBudget.abelCost ξ := by
  have hl : 0 ≤ |Real.pi * (ξ.re + ξ.im)| * Real.log 2 :=
    mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))
  dsimp [MellinBudget.abelCost]
  nlinarith [sq_nonneg (|Real.pi * (ξ.re + ξ.im)| * Real.log 2)]

set_option maxHeartbeats 2600000 in
theorem phase_firstFamilyEnergy_mass {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z I
        (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P)) hn0 q) ≤
      MellinBudget.abelCost ξ * firstMassBudget U V P Z F hZ := by
  apply (phase_firstFamilyEnergy_sum_le hU hV hP hZ hF I hI hIP hn0 hcard ξ hdiv).trans
  have hr : 0 ≤ 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P := by positivity
  have hh := mul_le_mul_of_nonneg_right (one_le_abelCost ξ) hr
  dsimp only [firstMassBudget]
  nlinarith

set_option maxHeartbeats 2600000 in
theorem negative_phase_firstFamilyEnergy_mass {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (I : Finset ℤ) (hI : IntervalMean.IsInterval I) (hIP : IntervalMean.InWindow I P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hcard : (I.card : ℝ) ≤ 2 * P) (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (I.image (fun n => -n))
        (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
        (SpectralProbe.Conjugation.negate_nonzero I hn0) q) ≤
      MellinBudget.abelCost ξ * firstMassBudget U V P Z F hZ := by
  apply (negative_phase_firstFamilyEnergy_sum_le hU hV hP hZ hF
    I hI hIP hn0 hcard ξ hdiv).trans
  have hr : 0 ≤ 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P := by positivity
  have hh := mul_le_mul_of_nonneg_right (one_le_abelCost ξ) hr
  dsimp only [firstMassBudget]
  nlinarith

set_option maxHeartbeats 2600000 in
theorem sqrt_abel_mul_le (ξ : ℂ) {A : ℝ} (hA : 0 ≤ A) :
    Real.sqrt (MellinBudget.abelCost ξ * A) ≤
      MellinBudget.abelCost ξ * Real.sqrt A := by
  have ha := one_le_abelCost ξ
  rw [Real.sqrt_mul (MellinBudget.abelCost_nonneg ξ)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_self_iff.mpr (Or.inr ha)) (Real.sqrt_nonneg A)

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.AverageScale
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory

set_option maxHeartbeats 2600000 in
theorem intervalSup_scale (L : ℝ) {Y Z P : ℝ}
    (hY : 0 < Y) (hZ : 0 < Z) (hP : 0 < P) :
    IntervalMean.intervalSup L Y P hY ≤
      (max 1 (Y / Z)) ^ (1 / 2 : ℝ) * IntervalMean.intervalSup L Z P hZ := by
  apply IntervalMean.intervalSup_le L Y hY hP
  intro I hI hIP
  apply (IntervalMean.mean_scale L hZ hY I (fun _ => 1)
    (IntervalMean.nonzero_of_inWindow hP hIP)).trans
  exact mul_le_mul_of_nonneg_left
    (IntervalMean.intervalMean_le_sup L Z hZ hI hIP _)
    (Real.rpow_nonneg (by positivity) _)

set_option maxHeartbeats 2600000 in
theorem intervalSup_mono_height (L : ℝ) {Y Z P : ℝ}
    (hY : 0 < Y) (hZ : 0 < Z) (hP : 0 < P) (hYZ : Y ≤ Z) :
    IntervalMean.intervalSup L Y P hY ≤ IntervalMean.intervalSup L Z P hZ := by
  have hh := intervalSup_scale L hY hZ hP
  simpa only [max_eq_left ((div_le_one hZ).mpr hYZ), Real.one_rpow, one_mul] using hh

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.MassAlgebra
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open IntervalMean

set_option maxHeartbeats 2600000 in
def averagedMassConstant : ℝ := 16 * Real.exp 301000 + 32 * averageConstant

set_option maxHeartbeats 2600000 in
theorem averagedMassConstant_pos : 0 < averagedMassConstant := by
  unfold averagedMassConstant
  have hc := averageConstant_pos
  positivity

set_option maxHeartbeats 2600000 in
theorem scaled_level_power {L k : ℝ} (hL : 0 ≤ L) (hk : 1 ≤ k) :
    (k * L) ^ (1 + 5 * d) ≤ k ^ (2 : ℕ) * L ^ (1 + 5 * d) := by
  rw [Real.mul_rpow (by linarith : 0 ≤ k) hL]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL _)
  calc
    _ ≤ k ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by norm_num [d])
    _ = _ := Real.rpow_ofNat _ _

set_option maxHeartbeats 2600000 in
theorem firstMassBudget_of_three_intervals {U V P F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 0 < P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F)
    (hZ : 0 < (U * V) ^ 2 / P)
    (h₁ : intervalSup (U * V) ((U * V) ^ 2 / P) P hZ ≤
      averageConstant * (U * V) ^ (1 + 5 * d) * P)
    (h₂ : intervalSup (2 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
      averageConstant * (2 * (U * V)) ^ (1 + 5 * d) * P)
    (h₃ : intervalSup (4 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
      averageConstant * (4 * (U * V)) ^ (1 + 5 * d) * P) :
    firstMassBudget U V P ((U * V) ^ 2 / P) F hZ ≤
      averagedMassConstant * F * (U * V) ^ (1 + 5 * d) * P := by
  have hc := averageConstant_pos
  have hLP : U * V ≤ (U * V) ^ (1 + 5 * d) := by
    calc
      _ = (U * V) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num [d])
  have hreg : 8 * Real.exp 301000 * (1 + P / (U * V)) * (U * V) * P ≤
      16 * Real.exp 301000 * F * (U * V) ^ (1 + 5 * d) * P := by
    have hr := (div_le_one (mul_pos hU hV)).mpr hPL
    calc
      _ ≤ 16 * Real.exp 301000 * (U * V) * P := by
        have hh := mul_le_mul_of_nonneg_left
          (add_le_add (le_refl (1 : ℝ)) hr)
          (show 0 ≤ 8 * Real.exp 301000 * (U * V) * P by positivity)
        convert hh using 1 <;> ring
      _ ≤ 16 * Real.exp 301000 * F * (U * V) ^ (1 + 5 * d) * P := by
        have hh := mul_le_mul hF hLP (mul_pos hU hV).le (by linarith : 0 ≤ F)
        simp only [one_mul] at hh
        nlinarith [mul_nonneg (show 0 ≤ 16 * Real.exp 301000 by positivity) hP.le,
          mul_le_mul_of_nonneg_left hh (show 0 ≤ 16 * Real.exp 301000 * P by positivity)]
  have htwo := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scaled_level_power (mul_pos hU hV).le (by norm_num : (1 : ℝ) ≤ 2))
      averageConstant_pos.le) hP.le
  have hfour := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scaled_level_power (mul_pos hU hV).le (by norm_num : (1 : ℝ) ≤ 4))
      averageConstant_pos.le) hP.le
  have hsum : intervalSup (U * V) ((U * V) ^ 2 / P) P hZ +
      intervalSup (2 * (U * V)) ((U * V) ^ 2 / P) P hZ +
      intervalSup (4 * (U * V)) ((U * V) ^ 2 / P) P hZ ≤
        32 * averageConstant * (U * V) ^ (1 + 5 * d) * P := by
    have hh := add_le_add (add_le_add h₁ (h₂.trans htwo)) (h₃.trans hfour)
    have hn : 0 ≤ averageConstant * (U * V) ^ (1 + 5 * d) * P := by positivity
    norm_num only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num,
      show (4 : ℝ) ^ (2 : ℕ) = 16 by norm_num] at hh
    nlinarith
  have hh := add_le_add hreg (mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ F))
  convert hh using 1 <;> simp only [firstMassBudget, averagedMassConstant] <;> ring

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.AverageInput
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open IntervalMean

set_option maxHeartbeats 2600000 in
theorem averaged_firstMassBudget {U V P F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 1 ≤ P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F) (hZ : 0 < (U * V) ^ 2 / P) :
    firstMassBudget U V P ((U * V) ^ 2 / P) F hZ ≤
      averagedMassConstant * F * (U * V) ^ (1 + 5 * d) * P := by
  have hP0 := zero_lt_one.trans_le hP
  have hZ₂ : 0 < (2 * (U * V)) ^ 2 / P := by positivity
  have hZ₄ : 0 < (4 * (U * V)) ^ 2 / P := by positivity
  have hs₂ : (U * V) ^ 2 / P ≤ (2 * (U * V)) ^ 2 / P :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (U * V)]) hP0.le
  have hs₄ : (U * V) ^ 2 / P ≤ (4 * (U * V)) ^ 2 / P :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (U * V)]) hP0.le
  apply firstMassBudget_of_three_intervals hU hV hL hP0 hPL hF hZ
  · exact interval_average_bound hL hP hPL
  · exact (intervalSup_mono_height (2 * (U * V)) hZ hZ₂ hP0 hs₂).trans
      (interval_average_bound (by linarith) hP (by linarith))
  · exact (intervalSup_mono_height (4 * (U * V)) hZ hZ₄ hP0 hs₄).trans
      (interval_average_bound (by linarith) hP (by linarith))

set_option maxHeartbeats 2600000 in
theorem averaged_firstMassBudget_factored {U V P F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 1 ≤ P)
    (hPL : P ≤ U * V) (hF : 1 ≤ F) (hZ : 0 < (U * V) ^ 2 / P) :
    firstMassBudget U V P ((U * V) ^ 2 / P) F hZ ≤
      (averagedMassConstant * F * (U * V) ^ (5 * d)) * (U * V) * P := by
  apply (averaged_firstMassBudget hU hV hL hP hPL hF hZ).trans_eq
  rw [Real.rpow_add (mul_pos hU hV), Real.rpow_one]
  ring

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.SourceEnergy
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset SpectralProbe PairPrimeMoment DIAverage DIBilinear DIMellin

set_option maxHeartbeats 600000 in
theorem firstFamilyEnergy_congr {U V P Z : ℝ} (hZ : 0 < Z)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hab : ∀ n ∈ I, a n = b n) (q : coprimeDyadicPairs U V) :
    firstFamilyEnergy P Z I a hn0 q = firstFamilyEnergy P Z I b hn0 q := by
  unfold firstFamilyEnergy
  rw [MellinBudget.surfaceMass_congr _ hZ I a b hn0 hab]
  congr 2
  exact sum_congr rfl (fun n hn => by rw [hab n hn])

set_option maxHeartbeats 600000 in
theorem source_positive_column_eq {P : ℝ} (ξ : ℂ) {n : ℤ}
    (hn : n ∈ natCarrier (frequencyWindow P)) :
    natCoefficient (typeISecondCHColumn P ξ) n =
      geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P) := by
  obtain ⟨m, _, rfl⟩ := mem_image.mp hn
  simp only [natCoefficient, typeISecondCHColumn, Int.ofNat_eq_natCast,
    Int.toNat_natCast, Int.natAbs_natCast]

set_option maxHeartbeats 600000 in
theorem source_firstFamilyEnergy_bound {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (natCarrier (frequencyWindow P))
        (natCoefficient (typeISecondCHColumn P ξ))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) q) ≤
      MellinBudget.abelCost ξ * firstMassBudget U V P Z F hZ := by
  have hc : ((natCarrier (frequencyWindow P)).card : ℝ) ≤ 2 * P :=
    (Nat.cast_le.mpr (card_image_le : (natCarrier (frequencyWindow P)).card ≤
      (frequencyWindow P).card)).trans (frequencyWindow_card hP.le)
  have hh := phase_firstFamilyEnergy_mass hU hV hP hZ hF
    (natCarrier (frequencyWindow P)) (MellinBudget.frequencyWindow_isInterval hP)
    (MellinBudget.frequencyWindow_inWindow hP)
    (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) hc ξ hdiv
  convert hh using 1
  apply sum_congr rfl
  intro q _
  exact firstFamilyEnergy_congr hZ _ _ _ _ (fun n hn => source_positive_column_eq ξ hn) q

set_option maxHeartbeats 600000 in
theorem negativeFrequencyWindow_eq_image (P : ℝ) :
    negativeFrequencyWindow P =
      (natCarrier (frequencyWindow P)).image (fun n => -n) := by
  simp only [negativeFrequencyWindow, natCarrier, image_image, Function.comp_def,
    Int.ofNat_eq_natCast]

set_option maxHeartbeats 600000 in
theorem source_negative_firstFamilyEnergy_bound {U V P Z F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hZ : 0 < Z) (hF : 0 ≤ F)
    (ξ : ℂ)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    (∑ q : coprimeDyadicPairs U V,
      firstFamilyEnergy P Z (negativeFrequencyWindow P) (typeISecondCHColumnInt P ξ)
        (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn)) q) ≤
      MellinBudget.abelCost ξ * firstMassBudget U V P Z F hZ := by
  have hc : ((natCarrier (frequencyWindow P)).card : ℝ) ≤ 2 * P :=
    (Nat.cast_le.mpr (card_image_le : (natCarrier (frequencyWindow P)).card ≤
      (frequencyWindow P).card)).trans (frequencyWindow_card hP.le)
  have hh := negative_phase_firstFamilyEnergy_mass hU hV hP hZ hF
    (natCarrier (frequencyWindow P)) (MellinBudget.frequencyWindow_isInterval hP)
    (MellinBudget.frequencyWindow_inWindow hP)
    (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) hc ξ hdiv
  change (∑ q : coprimeDyadicPairs U V,
    firstFamilyEnergy P Z (negativeFrequencyWindow P)
      (fun n => geometricMellinPhase ((ξ.re + ξ.im) / 2) ((n.natAbs : ℝ) / P))
      (fun _ hn => ne_of_lt (negativeFrequencyWindow_neg hn)) q) ≤ _
  simpa only [negativeFrequencyWindow_eq_image] using hh

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.SourceBudget
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset Set MeasureTheory MaassPoincare KuznetsovRadial SpectralProbe BesselTransform
  PairPrimeMoment DIAverage DIBilinear DIMellin

set_option maxHeartbeats 1200000 in
def holomorphicSourceBudget (U V P Q D E : ℝ) : ℝ :=
  1600 * D * U * Real.sqrt (V * P) *
    Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) * Real.sqrt E

set_option maxHeartbeats 1200000 in
def sourceGeometryBudget (U V P Q Cgeo D Y F E : ℝ)
    (hZ : 0 < (U * V) ^ 2 / P) : ℝ :=
  holomorphicSourceBudget U V P Q D E +
    spectralFamilyBudget U V Q Cgeo D Y 1
      (firstMassBudget U V P ((U * V) ^ 2 / P) F hZ) E

set_option maxHeartbeats 1200000 in
theorem spectralFamilyBudget_abel {U V Q Cgeo D Y d A R E : ℝ}
    (hU : 0 ≤ U) (hY : 1 ≤ Y) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (ξ : ℂ) (hA : A ≤ MellinBudget.abelCost ξ * R) :
    spectralFamilyBudget U V Q Cgeo D Y d A E ≤
      (MellinBudget.abelCost ξ * d) * spectralFamilyBudget U V Q Cgeo D Y 1 R E := by
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  have hroot : Real.sqrt (2 * D ^ 2 * U * A) ≤
      MellinBudget.abelCost ξ * Real.sqrt (2 * D ^ 2 * U * R) := by
    calc
      _ ≤ Real.sqrt (2 * D ^ 2 * U * (MellinBudget.abelCost ξ * R)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA (by positivity))
      _ = Real.sqrt (MellinBudget.abelCost ξ * (2 * D ^ 2 * U * R)) := by congr 1; ring
      _ ≤ _ := sqrt_abel_mul_le ξ (by positivity)
  have hK : 0 ≤ 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) *
      classicalGain (U * V) V Cgeo :=
    mul_nonneg (by positivity) (classicalGain_nonneg _ _ _)
  unfold spectralFamilyBudget
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hroot hK) (Real.sqrt_nonneg _)).trans_eq
  ring

set_option maxHeartbeats 1200000 in
theorem sourceGeometryBudget_nonneg {U V P Q Cgeo D Y F E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hZ : 0 < (U * V) ^ 2 / P) :
    0 ≤ sourceGeometryBudget U V P Q Cgeo D Y F E hZ := by
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  unfold sourceGeometryBudget holomorphicSourceBudget spectralFamilyBudget
  exact add_nonneg (by positivity)
    (mul_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (classicalGain_nonneg _ _ _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

set_option maxHeartbeats 1200000 in
theorem sameSign_source_pointwise {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) (ξ : ℂ) :
    ‖typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (fixedSourceCost 0 P₀ P * planeCauchyKernel ξ) *
        sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity) := by
  let d := derivativeBudget
    (typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
  have hd : 0 ≤ d := derivativeBudget_nonneg _
  have hY1 := typeISecondCSource_window_one hY
  have hZ : 0 < (U * V) ^ 2 / P := by positivity
  have hc : (∑ n ∈ frequencyWindow P, ‖typeISecondCHColumn P ξ n‖ ^ 2) ≤ 2 * P := by
    simpa only [typeISecondCHColumn_norm, one_pow, sum_const, nsmul_eq_mul, mul_one]
      using frequencyWindow_card hP.le
  have hb := sameSign_coprime_geometry_bound hU hV hP hQ hD hd
    (frequencyWindow P) (frequencyWindow Q) (typeISecondCHColumn P ξ)
    (typeISecondCBColumn C P Q Y B ξ) (fun _ hn => frequencyWindow_pos hn)
    (fun _ hn => frequencyWindow_pos hn)
    (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    hY1 (fun _ => le_rfl) hscale (fun _ hn => (frequencyWindow_bounds hP.le hn).2)
    (fun _ hn => (frequencyWindow_bounds hQ.le hn).2) hc
  simp only [typeISecondCBColumn_norm] at hb
  have he := source_firstFamilyEnergy_bound (zero_lt_one.trans hU) hV hP hZ hF ξ hdiv
  have hs := spectralFamilyBudget_abel (V := V) (Q := Q) (Cgeo := Cgeo) (D := D)
    (E := columnEnergy Q B) (zero_lt_one.trans hU).le hY1 hd
    (firstMassBudget_nonneg (zero_lt_one.trans hU) hV hP hZ hF) ξ he
  have hholo :
      1600 * d * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + Q / (U * V))) *
          Real.sqrt (columnEnergy Q B) ≤
      (MellinBudget.abelCost ξ * d) * holomorphicSourceBudget U V P Q D (columnEnergy Q B) := by
    have hh := mul_le_mul_of_nonneg_right (one_le_abelCost ξ)
      (show 0 ≤ d * holomorphicSourceBudget U V P Q D (columnEnergy Q B) by
        unfold holomorphicSourceBudget; positivity)
    convert hh using 1 <;> unfold holomorphicSourceBudget <;> ring
  have hgeom : ‖typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (MellinBudget.abelCost ξ * d) *
        sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) hZ := by
    apply hb.trans
    change _ ≤ _
    convert add_le_add hholo hs using 1 <;>
      dsimp only [sourceGeometryBudget, columnEnergy] <;> ring
  exact hgeom.trans (mul_le_mul_of_nonneg_right
    (MellinBudget.sourceTest_abel_fixed_budget hP hP₀ hY negative ξ)
    (sourceGeometryBudget_nonneg (zero_lt_one.trans hU) hV hP hQ hD hY1 hF
      (columnEnergy_nonneg Q B) hZ))

set_option maxHeartbeats 1200000 in
theorem opposite_source_pointwise {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) (ξ : ℂ) :
    ‖typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (fixedSourceCost 0 P₀ P * planeCauchyKernel ξ) *
        (2 * sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity)) := by
  let d := derivativeBudget
    (typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
  have hd : 0 ≤ d := derivativeBudget_nonneg _
  have hY1 := typeISecondCSource_window_one hY
  have hZ : 0 < (U * V) ^ 2 / P := by positivity
  have hb := opposite_coprime_raw_geometry_bound hU hV hP hQ hD hd
    (negativeFrequencyWindow P) (natCarrier (frequencyWindow Q))
    (typeISecondCHColumnInt P ξ)
    (fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q))
    (fun _ hn => negativeFrequencyWindow_neg hn)
    (natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn))
    (fun _ => typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)
    hY1 (fun _ => le_rfl) hscale (fun _ hn => (negativeFrequencyWindow_bounds hP.le hn).2)
    (natCarrier_length _ (fun _ hn => (frequencyWindow_bounds hQ.le hn).2))
  simp only [natCoefficient_energy, typeISecondCBColumn_norm] at hb
  have he := source_negative_firstFamilyEnergy_bound (zero_lt_one.trans hU) hV hP hZ hF ξ hdiv
  have hs := spectralFamilyBudget_abel (V := V) (Q := Q) (Cgeo := Cgeo) (D := D)
    (E := columnEnergy Q B) (zero_lt_one.trans hU).le hY1 hd
    (firstMassBudget_nonneg (zero_lt_one.trans hU) hV hP hZ hF) ξ he
  have hholo : 0 ≤ holomorphicSourceBudget U V P Q D (columnEnergy Q B) := by
    unfold holomorphicSourceBudget
    positivity
  have hgeom : ‖typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      (MellinBudget.abelCost ξ * d) *
        (2 * sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) hZ) := by
    apply hb.trans
    apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)).trans
    dsimp only [sourceGeometryBudget]
    have hh := mul_nonneg (mul_nonneg (MellinBudget.abelCost_nonneg ξ) hd) hholo
    dsimp only [columnEnergy] at *
    nlinarith
  exact hgeom.trans (mul_le_mul_of_nonneg_right
    (MellinBudget.sourceTest_abel_fixed_budget hP hP₀ hY negative ξ)
    (mul_nonneg (by norm_num) (sourceGeometryBudget_nonneg
      (zero_lt_one.trans hU) hV hP hQ hD hY1 hF (columnEnergy_nonneg Q B) hZ)))

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.SourceIntegral
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIBilinear DIMellin

set_option maxHeartbeats 1200000 in
theorem sameSign_source_integral_bound {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
        Real.pi ^ 2 * fixedSourceCost 0 P₀ P *
          sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity) := by
  have hp := sameSign_source_pointwise (C := C) hU hV hD hP hQ hP₀ hY negative B hscale hF hdiv
  have hi := integrable_and_norm_integral_le_kernel
    (C := fixedSourceCost 0 P₀ P *
      sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity))
    (typeISecondCSameSignIntegrand_continuous hU hV D C P P₀ Q Y hY negative B)
    (fun ξ => by convert hp ξ using 1 <;> ring)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  ring

set_option maxHeartbeats 1200000 in
theorem opposite_source_integral_bound {U V Cgeo D C P Q P₀ Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hP₀ : 0 < P₀) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hscale : Y = Cgeo * V * Real.sqrt U / Real.sqrt (P * Q)) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    Integrable (typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B) ∧
      ‖∫ ξ : ℂ, typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
        2 * Real.pi ^ 2 * fixedSourceCost 0 P₀ P *
          sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity) := by
  have hp := opposite_source_pointwise (C := C) hU hV hD hP hQ hP₀ hY negative B hscale hF hdiv
  have hi := integrable_and_norm_integral_le_kernel
    (C := fixedSourceCost 0 P₀ P *
      (2 * sourceGeometryBudget U V P Q Cgeo D Y F (columnEnergy Q B) (by positivity)))
    (typeISecondCOppositeIntegrand_continuous hU hV D C P P₀ Q Y hY negative B)
    (fun ξ => by convert hp ξ using 1 <;> ring)
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  ring

set_option maxHeartbeats 1200000 in
theorem sameSign_fullSource_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCSameSignFullSource D C P Q negative B‖ ≤
      Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) := by
  rw [typeISecondCSameSignFullSource_eq_integral hU hV hD hC hP hQ hY hscale]
  apply (sameSign_source_integral_bound hU hV hD.le hP hQ (by positivity) hY
    negative B ?_ hF hdiv).2
  rw [hscale]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

set_option maxHeartbeats 1200000 in
theorem opposite_fullSource_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCOppositeFullSource D C P Q negative B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) := by
  rw [typeISecondCOppositeFullSource_eq_raw hU hV hC hP hQ hY hscale,
    typeISecondCOppositeRawSource_eq_integral hU hV hD hC hP hQ hY hscale]
  apply (opposite_source_integral_bound hU hV hD.le hP hQ (by positivity) hY
    negative B ?_ hF hdiv).2
  rw [hscale]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.CutoffTrim
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset PairPrimeMoment

open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 2600000 in
def activeCompactModuli (C : ℝ) : Finset ℕ+ :=
  (typeISecondCompactPNats C).filter (fun c => (c : ℝ) ≤ 5 * C)

set_option maxHeartbeats 2600000 in
theorem schwartzPhi_zero_above {C : ℝ} (hC : 0 < C) (r : ℕ) (c : ℕ+)
    (hc : 5 * C < (c : ℝ)) : DICutoff.schwartzPhi r ((c : ℝ) / C) = 0 := by
  change (DICutoff.phi r ((c : ℝ) / C) : ℂ) = 0
  apply Complex.ofReal_eq_zero.mpr
  have hh := DICutoff.phi_derivative_zero_outside r 0
    (show (c : ℝ) / C ∉ Set.Icc (0 : ℝ) 5 by
      intro hn
      have hq := (lt_div_iff₀ hC).mpr hc
      linarith [hn.2])
  simpa only [iteratedDeriv_zero] using hh

set_option maxHeartbeats 2600000 in
theorem blockCount_active_moduli (r : ℕ) {D C : ℝ} (hC : 0 < C)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs Ws (activeCompactModuli C) B =
    DIPoisson.blockCount (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs Ws (typeISecondCompactPNats C) B := by
  simp only [DIPoisson.blockCount, DIPoisson.blockCells, sum_product]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  rw [activeCompactModuli, sum_filter]
  apply sum_congr rfl
  intro c _
  by_cases hc : (c : ℝ) ≤ 5 * C
  · rw [if_pos hc]
  · rw [if_neg hc]
    simp only [DIPoisson.cellCount, schwartzPhi_zero_above hC r c (lt_of_not_ge hc),
      zero_mul, ite_self, mul_zero]

set_option maxHeartbeats 2600000 in
theorem blockFrequency_active_moduli (r : ℕ) {D C : ℝ} (hC : 0 < C)
    (Us Vs : Finset ℕ+) (Ws : Finset ℤ) (B : ℕ+ → ℕ+ → ℤ → ℂ) (h : ℤ) :
    DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs Ws (activeCompactModuli C) B h =
    DIPoisson.blockFrequency (DICutoff.schwartzPhi r) (DICutoff.schwartzPhi r)
      D C Us Vs Ws (typeISecondCompactPNats C) B h := by
  simp only [DIPoisson.blockFrequency, DIPoisson.blockCells, sum_product]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  rw [activeCompactModuli, sum_filter]
  apply sum_congr rfl
  intro c _
  by_cases hc : (c : ℝ) ≤ 5 * C
  · rw [if_pos hc]
  · rw [if_neg hc]
    simp only [DIPoisson.cellFrequency, schwartzPhi_zero_above hC r c (lt_of_not_ge hc),
      zero_mul, ite_self, mul_zero]

set_option maxHeartbeats 2600000 in
theorem rounded_compact_tail_M0 {x D C U V W : ℝ}
    (hx : (ClassicalDI.M0 : ℝ) ^ (1 / 4 : ℝ) ≤ x)
    (hD : 1 ≤ D) (hDX : D ≤ x ^ (3 : ℕ))
    (hC : 1 ≤ C) (hCX : C ≤ x ^ (3 : ℕ))
    (hUX : U ≤ x ^ (3 : ℕ)) (hVX : V ≤ x ^ (3 : ℕ)) (hWX : W ≤ x ^ (3 : ℕ))
    (Us Vs : Finset ℕ+) (F : Finset ℤ)
    (hUs : ∀ u ∈ Us, ((u : ℕ) : ℝ) ≤ 2 * U)
    (hVs : ∀ v ∈ Vs, ((v : ℕ) : ℝ) ≤ 2 * V)
    (hF : (F.card : ℝ) ≤ 2 * W) (B : ℕ+ → ℕ+ → ℤ → ℂ) :
    ‖DIPoisson.blockCount (DICutoff.schwartzPhi DICutoff.order)
        (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B -
      ∑ h ∈ DIPoisson.finiteFrequencies
        (secondHRoundHeight (completionHeight spectralLoss x V C D)),
        DIPoisson.blockFrequency (DICutoff.schwartzPhi DICutoff.order)
          (DICutoff.schwartzPhi DICutoff.order) D C Us Vs F (typeISecondCompactPNats C) B h‖ ≤
      x ^ (-90 : ℝ) * Real.sqrt (DITail.coefficientMass Us Vs F B) := by
  have hC0 : 0 < C := by linarith
  have hh := rounded_tail_M0 hx hD hDX hC hCX hUX hVX hWX Us Vs (activeCompactModuli C)
    F hUs hVs (fun _ hc => (mem_filter.mp hc).2) hF B
  simpa only [blockCount_active_moduli _ hC0, blockFrequency_active_moduli _ hC0] using hh

end

end Erdos287.ClassicalDI.CorrectedBound
end

-- Adapted from Erdos287.ClassicalDI.CorrectedBound.NativeSource
section
namespace Erdos287.ClassicalDI.CorrectedBound

noncomputable section

open Finset MeasureTheory PairPrimeMoment DIAverage DIBilinear DIMellin

set_option maxHeartbeats 1200000 in
theorem sourceGeometryBudget_mono_energy {U V P Q Cgeo D Y F E E' : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hY : 1 ≤ Y) (hZ : 0 < (U * V) ^ 2 / P) (hE : E ≤ E') :
    sourceGeometryBudget U V P Q Cgeo D Y F E hZ ≤
      sourceGeometryBudget U V P Q Cgeo D Y F E' hZ := by
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    linarith [Real.log_nonneg (show 1 ≤ 2 * Y by linarith)]
  unfold sourceGeometryBudget holomorphicSourceBudget spectralFamilyBudget
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE (by positivity)))
      (mul_nonneg (mul_nonneg (by positivity) (classicalGain_nonneg _ _ _))
        (Real.sqrt_nonneg _))

set_option maxHeartbeats 1200000 in
theorem fullSwitch_source_bound {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hP : 0 < P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (negative opposite : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCFullSwitch D C P Q negative opposite B‖ ≤
      2 * Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) := by
  unfold typeISecondCFullSwitch
  split_ifs
  · exact opposite_fullSource_bound hU hV hD hC hP hQ hY hscale negative B hF hdiv
  · have hh := sameSign_fullSource_bound hU hV hD hC hP hQ hY hscale negative B hF hdiv
    have hp : 0 ≤ Real.pi ^ 2 * fixedSourceCost 0 (2 * V * C / D) P *
        sourceGeometryBudget U V P Q (C / (2 * Real.pi)) D Y F
          (columnEnergy Q B) (by positivity) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (fixedSourceCost_nonneg _ _ _))
        (sourceGeometryBudget_nonneg (zero_lt_one.trans hU) hV hP hQ hD.le
          (typeISecondCSource_window_one hY) hF (columnEnergy_nonneg Q B) (by positivity))
    linarith

end

end Erdos287.ClassicalDI.CorrectedBound
end
