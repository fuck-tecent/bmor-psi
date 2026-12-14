import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIProbe00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.DIBilinear.DyadicCauchy
section
namespace Erdos287.DIBilinear

open scoped BigOperators

set_option maxHeartbeats 2600000 in
noncomputable def naturalDyadicWindow (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => X ≤ (n : ℝ))

set_option maxHeartbeats 2600000 in
lemma naturalDyadicWindow_mem {X : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : n ∈ naturalDyadicWindow X) :
    X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
  have h := Finset.mem_filter.mp hn
  exact ⟨h.2, (Nat.cast_le.mpr (Finset.mem_Icc.mp h.1).2).trans (Nat.floor_le (by positivity))⟩

set_option maxHeartbeats 2600000 in
lemma naturalDyadicWindow_card {X : ℝ} (hX : 0 ≤ X) :
    ((naturalDyadicWindow X).card : ℝ) ≤ 2 * X := by
  have hh := Finset.card_filter_le (s := Finset.Icc 1 ⌊2 * X⌋₊) (p := fun n : ℕ => X ≤ (n : ℝ))
  have hc : (Finset.Icc 1 ⌊2 * X⌋₊).card = ⌊2 * X⌋₊ := by simp [Nat.card_Icc]
  rw [hc] at hh
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))

set_option maxHeartbeats 2600000 in
noncomputable def dyadicPairWindow (U V : ℝ) : Finset (ℕ × ℕ) :=
  naturalDyadicWindow U ×ˢ naturalDyadicWindow V

set_option maxHeartbeats 2600000 in
lemma dyadicPairWindow_bounds {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (q : dyadicPairWindow U V) :
    (U ≤ (q.val.1 : ℝ) ∧ (q.val.1 : ℝ) ≤ 2 * U) ∧
      (V ≤ (q.val.2 : ℝ) ∧ (q.val.2 : ℝ) ≤ 2 * V) := by
  have hh := Finset.mem_product.mp q.property
  exact ⟨naturalDyadicWindow_mem hU hh.1, naturalDyadicWindow_mem hV hh.2⟩

set_option maxHeartbeats 2600000 in
lemma dyadicPairWindow_left_gt_one {U V : ℝ} (hU : 1 < U) (hV : 0 ≤ V)
    (q : dyadicPairWindow U V) : 1 < q.val.1 := by
  have hh := (dyadicPairWindow_bounds (zero_lt_one.trans hU).le hV q).1.1
  exact_mod_cast hU.trans_le hh

set_option maxHeartbeats 2600000 in
lemma dyadicPairWindow_right_pos {U V : ℝ} (hU : 0 ≤ U) (hV : 0 < V)
    (q : dyadicPairWindow U V) : 0 < q.val.2 := by
  have hh := (dyadicPairWindow_bounds hU hV.le q).2.1
  exact_mod_cast hV.trans_le hh

set_option maxHeartbeats 2600000 in
lemma dyadicPairWindow_card {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ((dyadicPairWindow U V).card : ℝ) ≤ 4 * U * V := by
  rw [dyadicPairWindow, Finset.card_product, Nat.cast_mul]
  have hh := mul_le_mul (naturalDyadicWindow_card hU) (naturalDyadicWindow_card hV)
    (Nat.cast_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * U)
  convert hh using 1 <;> ring

set_option maxHeartbeats 2600000 in
theorem norm_weighted_sum_le {ι : Type*} [Fintype ι] (d A B : ι → ℝ) (F : ι → ℂ)
    {K : ℝ} (hK : 0 ≤ K) (hd : ∀ i, 0 ≤ d i) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hF : ∀ i, ‖F i‖ ≤ K * Real.sqrt (A i) * Real.sqrt (B i)) :
    ‖∑ i, (d i : ℂ) * F i‖ ≤ K * Real.sqrt (∑ i, d i ^ 2 * A i) * Real.sqrt (∑ i, B i) := by
  calc
    _ ≤ ∑ i, ‖(d i : ℂ) * F i‖ := norm_sum_le _ _
    _ ≤ ∑ i, K * (Real.sqrt (d i ^ 2 * A i) * Real.sqrt (B i)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd i)]
      have hh := mul_le_mul_of_nonneg_left (hF i) (hd i)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hd i)]
      convert hh using 1 <;> ring
    _ = K * ∑ i, Real.sqrt (d i ^ 2 * A i) * Real.sqrt (B i) := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      have hh := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun i => mul_nonneg (sq_nonneg (d i)) (hA i)) hB
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hK

end Erdos287.DIBilinear
end

-- Adapted from Erdos287.DIBilinear.FullWeight
section
namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

open scoped ComplexConjugate

set_option maxHeartbeats 1800000 in
def fullRootWeight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (N : ℕ) (P : ℝ) : C(spectrum ℝ M, ℝ) :=
  exceptionalRootWeight M N P *
    ⟨fun r => Real.sqrt (decayingRegularSurfaceWeight r.val),
      Real.continuous_sqrt.comp (decayingRegularSurfaceWeight_continuous.comp continuous_subtype_val)⟩

set_option maxHeartbeats 1800000 in
lemma fullRootWeight_regular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ M) (hr : 1 / 4 ≤ r.val) :
    fullRootWeight M N P r = Real.sqrt (decayingRegularSurfaceWeight r.val) := by
  have he : Real.sqrt (1 / 4 - r.val) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  change (max 1 ((N : ℝ) / P)) ^ Real.sqrt (1 / 4 - r.val) *
    Real.sqrt (decayingRegularSurfaceWeight r.val) = _
  rw [he, Real.rpow_zero, one_mul]

set_option maxHeartbeats 1800000 in
lemma fullRootWeight_exceptional {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ M) (hr : r.val ≤ 1 / 4) :
    fullRootWeight M N P r = exceptionalRootWeight M N P r := by
  have he : Real.sqrt (r.val - 1 / 4) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  change exceptionalRootWeight M N P r *
    Real.sqrt ((1 / Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4))) /
      (1 + Real.sqrt (r.val - 1 / 4)) ^ 4) = _
  rw [he]
  simp

set_option maxHeartbeats 1800000 in
lemma fullRootWeight_regular_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ M) (hr : 1 / 4 ≤ r.val) :
    fullRootWeight M N P r ^ 2 = decayingRegularSurfaceWeight r.val := by
  rw [fullRootWeight_regular M N P r hr, Real.sq_sqrt (decayingRegularSurfaceWeight_nonneg _)]

set_option maxHeartbeats 1800000 in
lemma fullRootWeight_exceptional_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ M) (hr : r.val ≤ 1 / 4) :
    fullRootWeight M N P r ^ 2 = exceptionalWeightProfile M N P r := by
  rw [fullRootWeight_exceptional M N P r hr, exceptionalRootWeight_sq]

set_option maxHeartbeats 1800000 in
lemma realProjectionIndicator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : E →L[ℂ] E) (hR : IsSelfAdjoint R) (u : E) (B : Set ℝ) (hB : MeasurableSet B)
    (f : spectrum ℝ R → ℝ) :
    (∫ r, (Subtype.val ⁻¹' B).indicator f r ∂scalarMeasure R hR u) =
    ∫ r, f r ∂scalarMeasure R hR (realProjection R hR B hB u) := by
  rw [integral_indicator (hB.preimage measurable_subtype_coe)]
  exact (integral_scalarMeasure_spectralProjection R hR _ _ u f).symm

set_option maxHeartbeats 1800000 in
lemma integral_indicator_column {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (B : Set ℝ) (hB : MeasurableSet B) (f : spectrum ℝ (bandLaplacian hN U) → ℝ) :
    (∫ r, (Subtype.val ⁻¹' B).indicator f r ∂scalarMeasure (bandLaplacian hN U)
      (bandLaplacian_isSelfAdjoint hN U) (bandCoefficientVector hN U I a hn0)) =
    ∫ r, f r ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (subbandCoefficientVector hN U B hB I (fun n => conj (a n)) hn0) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  have hproj := surfaceBand_realProjection_eq hN U hM B hB
    (bandCoefficientVector hN U I a hn0) (bandCoefficientVector_projection hN U I a hn0)
  change realProjection M hM B hB (bandCoefficientVector hN U I a hn0) =
    surfaceSpectralProjection hN B hB (bandCoefficientVector hN U I a hn0) at hproj
  have h := realProjectionIndicator M hM (bandCoefficientVector hN U I a hn0) B hB f
  rw [hproj] at h
  simp only [subbandCoefficientVector, starRingEnd_apply, star_star]
  exact h

end

end Erdos287.DIBilinear
end

-- Adapted from Erdos287.DIBilinear.OppositeAggregate
section
namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DoubleHeight

set_option maxHeartbeats 1800000 in
def dyadicPairLevel_pos {U V : ℝ} (hU : 1 < U) (hV : 0 < V) (q : dyadicPairWindow U V) :
    0 < q.val.1 * q.val.2 :=
  Nat.mul_pos (by have hh := dyadicPairWindow_left_gt_one hU hV.le q; omega)
    (dyadicPairWindow_right_pos (zero_lt_one.trans hU).le hV q)

end

end Erdos287.DIBilinear
end

-- Adapted from Erdos287.DIBilinear.NatColumns
section
namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe

set_option maxHeartbeats 1800000 in
def natCarrier (I : Finset ℕ) : Finset ℤ := I.image Int.ofNat

set_option maxHeartbeats 1800000 in
def natCoefficient (a : ℕ → ℂ) (n : ℤ) : ℂ := a n.toNat

set_option maxHeartbeats 1800000 in
lemma natCarrier_nonzero (I : Finset ℕ) (hn : ∀ n ∈ I, 0 < n) :
    ∀ n ∈ natCarrier I, n ≠ 0 := by
  intro n hnI
  rcases Finset.mem_image.mp hnI with ⟨m, hm, rfl⟩
  change (m : ℤ) ≠ 0
  exact_mod_cast (hn m hm).ne'

set_option maxHeartbeats 1800000 in
lemma natCarrier_length (I : Finset ℕ) {P : ℝ} (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ∀ n ∈ natCarrier I, (n.natAbs : ℝ) ≤ 2 * P := by
  intro n hnI
  rcases Finset.mem_image.mp hnI with ⟨m, hm, rfl⟩
  change ((m : ℤ).natAbs : ℝ) ≤ 2 * P
  simpa only [Int.natAbs_natCast] using hnP m hm

set_option maxHeartbeats 1800000 in
lemma natCarrier_sum {A : Type*} [AddCommMonoid A] (I : Finset ℕ) (f : ℤ → A) :
    ∑ n ∈ natCarrier I, f n = ∑ n ∈ I, f (n : ℤ) := by
  apply Finset.sum_image
  intro a ha b hb hab
  exact Int.ofNat_inj.mp hab

set_option maxHeartbeats 1800000 in
lemma natCoefficient_energy (I : Finset ℕ) (a : ℕ → ℂ) :
    ∑ n ∈ natCarrier I, ‖natCoefficient a n‖ ^ 2 = ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [natCarrier_sum]
  simp only [natCoefficient, Int.toNat_natCast]

set_option maxHeartbeats 1800000 in
def natBandColumn {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℕ) (a : ℕ → ℂ) :
    Lp ℂ 2 (quotientArea N) := ∑ n ∈ I, a n • bandCoefficientAt hN U (n : ℤ)

set_option maxHeartbeats 1800000 in
lemma natBandColumn_eq {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℕ) (a : ℕ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) :
    natBandColumn hN U I a = bandCoefficientVector hN U (natCarrier I) (natCoefficient a)
      (natCarrier_nonzero I hn) := by
  rw [bandCoefficientVector_eq_sum, natCarrier_sum]
  simp only [natCoefficient, Int.toNat_natCast, natBandColumn]

set_option maxHeartbeats 1800000 in
lemma natBandColumn_eq_radial_sum {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℕ) (a : ℕ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) :
    natBandColumn hN U I a = ∑ n : I, a n • bandRadialCoefficient hN U (n : ℤ)
      (by exact_mod_cast (hn n n.property).ne') := by
  unfold natBandColumn
  rw [← Finset.sum_coe_sort I]
  apply Finset.sum_congr rfl
  intro n hnI
  rw [bandCoefficientAt, dif_pos (by exact_mod_cast (hn n n.property).ne' : (n : ℤ) ≠ 0)]

end

end Erdos287.DIBilinear
end

-- Adapted from Erdos287.DIBilinear.SameSignTrace
section
namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe BesselTransform
  DoubleHeight HolomorphicPoincare

open scoped Topology

set_option maxHeartbeats 1800000 in
def sameSignMixedGeometry {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) *
    mixedPhysicalGeometricSum (n := (n : ℤ)) (m := (m : ℤ)) hu hv (by exact_mod_cast (hn n n.property).ne')
      (by exact_mod_cast (hm m m.property).ne') (div_pos (Real.exp_pos (-10)) hY) g.physical

set_option maxHeartbeats 1800000 in
def mixedHolomorphicPairing {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v)
    (hu : 0 < u) {Y : ℝ} (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m

end

end Erdos287.DIBilinear
end

-- Adapted from Erdos287.DIBilinear.SameSign
section
namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe
  BesselTransform HolomorphicPoincare DoubleHeight

open scoped Topology

set_option maxHeartbeats 1800000 in
theorem mixedHolomorphicPairing_bound {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v)
    (hu : 0 < u) {Y : ℝ} (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hm : ∀ m ∈ I, 0 < m) (hn : ∀ n ∈ J, 0 < n)
    (hmP : ∀ m ∈ I, (m : ℝ) ≤ 2 * P) (hnQ : ∀ n ∈ J, (n : ℝ) ≤ 2 * Q) :
    ‖mixedHolomorphicPairing w hu g I J a b‖ ≤ 400 * derivativeBudget g *
      Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
      Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  have he : mixedHolomorphicPairing w hu g I J a b =
      ∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m := by
    unfold mixedHolomorphicPairing
    rw [Finset.sum_coe_sort I (fun m => ∑ n : J,
      (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m)]
    apply Finset.sum_congr rfl
    intro m hmI
    exact Finset.sum_coe_sort J (fun n => (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m)
  rw [he]
  exact mixedNeumannHolomorphicSpectrum_bilinear_bound w hu g I J a b hP hQ hm hn hmP hnQ

end

end Erdos287.DIBilinear
end

-- Adapted from Erdos287.DIBilinear.NativeNormalization
section
namespace Erdos287.DIBilinear

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DoubleHeight

set_option maxHeartbeats 1800000 in
def mixedOppositeRawGeometry {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) : ℂ :=
  ∑ m : I, ∑ n : J, (star (a m) * b n) *
    mixedPhysicalGeometricSum hu hv (ne_of_gt (hn n n.property)) (ne_of_lt (hm m m.property))
      (div_pos (Real.exp_pos (-10)) hY) g.physical

set_option maxHeartbeats 1800000 in
theorem mixedOppositeRawGeometry_eq {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hm : ∀ m ∈ I, m < 0) (hn : ∀ n ∈ J, 0 < n)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    mixedOppositeRawGeometry hu hv I J a b hm hn g hY =
      (Real.pi / 2 : ℝ) • mixedOppositeBilinearGeometry hu hv I J a b hm hn g hY := by
  unfold mixedOppositeRawGeometry mixedOppositeBilinearGeometry
  simp only [Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hmI
  apply Finset.sum_congr rfl
  intro n hnJ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

end

end Erdos287.DIBilinear
end
