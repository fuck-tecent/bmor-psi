import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack33
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIAux01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIBilin00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIFamily00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIKernel00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean01
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIMean02
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIPhysical00
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DIProbe00

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.ClassicalDI.MellinBudget.ColumnTransport
section
namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open MeasureTheory MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe PairPrimeMoment

open MaassPoincare.Conjugation

open scoped ComplexConjugate

set_option maxHeartbeats 2600000 in
theorem surfaceMass_negate {N : ℕ} (hN : 0 < N) (Y : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    IntervalMean.surfaceMass hN Y I a hn0 =
      IntervalMean.surfaceMass hN Y (I.image (fun n => -n))
        (fun n => star (a (-n))) (SpectralProbe.Conjugation.negate_nonzero I hn0) := by
  unfold IntervalMean.surfaceMass
  simp only [star_star]
  have hv := SpectralProbe.Conjugation.bandCoefficientVector_conjugate hN (1 / 4)
    I (fun n => star (a n)) hn0
  simp only [starRingEnd_apply, star_star] at hv
  rw [hv, surfaceSpectralMeasure_conjugate]

set_option maxHeartbeats 2600000 in
theorem mean_negate (L Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    IntervalMean.mean L Y I a hn0 =
      IntervalMean.mean L Y (I.image (fun n => -n)) (fun n => star (a (-n)))
        (SpectralProbe.Conjugation.negate_nonzero I hn0) := by
  unfold IntervalMean.mean
  exact Finset.sum_congr rfl (fun N _ => surfaceMass_negate _ Y I a hn0)

set_option maxHeartbeats 2600000 in
theorem surfaceMass_congr {N : ℕ} (hN : 0 < N) {Y : ℝ} (hY : 0 < Y)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hab : ∀ n ∈ I, a n = b n) :
    IntervalMean.surfaceMass hN Y I a hn0 = IntervalMean.surfaceMass hN Y I b hn0 := by
  have hvec : IntervalMean.growthVector hN Y hY I a hn0 =
      IntervalMean.growthVector hN Y hY I b hn0 := by
    simp_rw [IntervalMean.growthVector_eq_sum]
    exact Finset.sum_congr rfl (fun n hn => by rw [hab n hn])
  rw [← IntervalMean.growthVector_norm_sq hN Y hY I a hn0,
    ← IntervalMean.growthVector_norm_sq hN Y hY I b hn0, hvec]

set_option maxHeartbeats 2600000 in
theorem mean_congr (L : ℝ) {Y : ℝ} (hY : 0 < Y)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hab : ∀ n ∈ I, a n = b n) :
    IntervalMean.mean L Y I a hn0 = IntervalMean.mean L Y I b hn0 := by
  unfold IntervalMean.mean
  exact Finset.sum_congr rfl (fun N _ => surfaceMass_congr _ hY I a b hn0 hab)

set_option maxHeartbeats 2600000 in
theorem surfaceMass_unit_mul {N : ℕ} (hN : 0 < N) {Y : ℝ} (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (α : ℂ) (hα : ‖α‖ = 1) :
    IntervalMean.surfaceMass hN Y I (fun n => α * a n) hn0 =
      IntervalMean.surfaceMass hN Y I a hn0 := by
  have hvec : IntervalMean.growthVector hN Y hY I (fun n => α * a n) hn0 =
      star α • IntervalMean.growthVector hN Y hY I a hn0 := by
    simp_rw [IntervalMean.growthVector_eq_sum]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [star_mul, mul_smul]
    exact smul_comm _ _ _
  rw [← IntervalMean.growthVector_norm_sq hN Y hY I (fun n => α * a n) hn0,
    hvec, norm_smul, norm_star, hα, one_mul,
    IntervalMean.growthVector_norm_sq hN Y hY I a hn0]

set_option maxHeartbeats 2600000 in
theorem mean_unit_mul (L : ℝ) {Y : ℝ} (hY : 0 < Y)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (α : ℂ) (hα : ‖α‖ = 1) :
    IntervalMean.mean L Y I (fun n => α * a n) hn0 = IntervalMean.mean L Y I a hn0 := by
  unfold IntervalMean.mean
  exact Finset.sum_congr rfl (fun N _ => surfaceMass_unit_mul _ hY I a hn0 α hα)

set_option maxHeartbeats 2600000 in
theorem phase_as_twist {P : ℝ} (hP : 0 < P) (ξ : ℝ) {n : ℤ} (hn : n ≠ 0) :
    geometricMellinPhase ξ ((n.natAbs : ℝ) / P) =
      geometricMellinPhase (-ξ) P * spectralTwist (fun _ => 1) (2 * Real.pi * ξ) n := by
  have hnpos : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  simp only [geometricMellinPhase, spectralTwist, one_mul, ← Complex.exp_add]
  congr 1
  rw [Real.log_div hnpos.ne' hP.ne']
  push_cast
  ring

set_option maxHeartbeats 2600000 in
theorem mean_phase_eq_twist (L : ℝ) {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (I : Finset ℤ) (hn0 : ∀ n ∈ I, n ≠ 0) (ξ : ℝ) :
    IntervalMean.mean L Y I (fun n => geometricMellinPhase ξ ((n.natAbs : ℝ) / P)) hn0 =
      IntervalMean.mean L Y I (spectralTwist (fun _ => 1) (2 * Real.pi * ξ)) hn0 := by
  apply (mean_congr L hY I _ _ hn0
    (fun n hn => phase_as_twist hP ξ (hn0 n hn))).trans
  exact mean_unit_mul L hY I _ hn0 (geometricMellinPhase (-ξ) P)
    (geometricMellinPhase_norm _ _)

end

end Erdos287.ClassicalDI.MellinBudget
end

-- Adapted from Erdos287.DIMellin.Integration
section
namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory PairPrimeMoment

set_option maxHeartbeats 2600000 in
theorem integrable_and_norm_integral_le_kernel {f : ℂ → ℂ} {C : ℝ}
    (hf : Continuous f) (hbound : ∀ ξ, ‖f ξ‖ ≤ C * planeCauchyKernel ξ) :
    Integrable f ∧ ‖∫ ξ : ℂ, f ξ‖ ≤ C * Real.pi ^ 2 := by
  have hi : Integrable f := (planeCauchyKernel_integrable.const_mul C).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ξ : ℂ, ‖f ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℂ, C * planeCauchyKernel ξ := integral_mono hi.norm
      (planeCauchyKernel_integrable.const_mul C) hbound
    _ = _ := by rw [integral_const_mul, planeCauchyKernel_integral]

end

end Erdos287.DIMellin
end

-- Adapted from Erdos287.DIMellin.Source
section
namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set PairPrimeMoment BesselTransform

open scoped FourierTransform SchwartzMap

set_option maxHeartbeats 1600000 in
def signedSourceFrequency (negative : Bool) (P P₀ : ℝ) : ℝ := if negative then -(P / P₀) else P / P₀

set_option maxHeartbeats 1600000 in
lemma signedSourceFrequency_abs {P P₀ : ℝ} (hP : 0 < P) (hP₀ : 0 < P₀) (negative : Bool) :
    |signedSourceFrequency negative P P₀| = P / P₀ := by
  cases negative <;> simp only [signedSourceFrequency, Bool.false_eq_true, ite_false, ite_true,
    abs_neg, abs_of_pos (div_pos hP hP₀)]

end

end Erdos287.DIMellin
end

-- Adapted from Erdos287.DIMellin.Columns
section
namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set PairPrimeMoment DIBilinear

open scoped ComplexConjugate

set_option maxHeartbeats 1200000 in
def frequencyWindow (P : ℝ) : Finset ℕ := naturalDyadicWindow P

set_option maxHeartbeats 1200000 in
lemma frequencyWindow_pos {P : ℝ} {n : ℕ} (hn : n ∈ frequencyWindow P) : 0 < n :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1

set_option maxHeartbeats 1200000 in
lemma frequencyWindow_bounds {P : ℝ} (hP : 0 ≤ P) {n : ℕ} (hn : n ∈ frequencyWindow P) :
    P ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * P := naturalDyadicWindow_mem hP hn

set_option maxHeartbeats 1200000 in
lemma frequencyWindow_card {P : ℝ} (hP : 0 ≤ P) : ((frequencyWindow P).card : ℝ) ≤ 2 * P :=
  naturalDyadicWindow_card hP

set_option maxHeartbeats 1200000 in
def negativeFrequencyWindow (P : ℝ) : Finset ℤ := (frequencyWindow P).image (fun n : ℕ => -(n : ℤ))

set_option maxHeartbeats 1200000 in
lemma negativeFrequencyWindow_neg {P : ℝ} {n : ℤ} (hn : n ∈ negativeFrequencyWindow P) : n < 0 := by
  rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
  exact neg_neg_of_pos (by exact_mod_cast frequencyWindow_pos hm)

set_option maxHeartbeats 1200000 in
lemma negativeFrequencyWindow_bounds {P : ℝ} (hP : 0 ≤ P) {n : ℤ} (hn : n ∈ negativeFrequencyWindow P) :
    P ≤ (n.natAbs : ℝ) ∧ (n.natAbs : ℝ) ≤ 2 * P := by
  rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
  simpa only [Int.natAbs_neg, Int.natAbs_natCast] using frequencyWindow_bounds hP hm

end

end Erdos287.DIMellin
end

-- Adapted from Erdos287.ClassicalDI.MellinBudget.FrequencyInterval
section
namespace Erdos287.ClassicalDI.MellinBudget

noncomputable section

open Finset SpectralProbe DIBilinear DIMellin

set_option maxHeartbeats 2600000 in
theorem natCarrier_frequencyWindow {P : ℝ} (hP : 0 < P) :
    natCarrier (frequencyWindow P) = Icc (⌈P⌉ : ℤ) (⌊2 * P⌋ : ℤ) := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    have hb := frequencyWindow_bounds hP.le hm
    exact mem_Icc.mpr
      ⟨Int.ceil_le.mpr (by exact_mod_cast hb.1),
        Int.le_floor.mpr (by exact_mod_cast hb.2)⟩
  · intro hn
    have hlo : P ≤ (n : ℝ) := Int.ceil_le.mp (mem_Icc.mp hn).1
    have hhi : (n : ℝ) ≤ 2 * P := Int.le_floor.mp (mem_Icc.mp hn).2
    have hnpos : 0 < n := by exact_mod_cast hP.trans_le hlo
    have he : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnpos.le
    have heR : (n.toNat : ℝ) = n := by exact_mod_cast he
    apply mem_image.mpr
    refine ⟨n.toNat, ?_, he⟩
    change n.toNat ∈ naturalDyadicWindow P
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · exact Nat.le_floor (heR.le.trans hhi)
    · exact hlo.trans_eq heR.symm

set_option maxHeartbeats 2600000 in
theorem frequencyWindow_isInterval {P : ℝ} (hP : 0 < P) :
    IntervalMean.IsInterval (natCarrier (frequencyWindow P)) :=
  ⟨⌈P⌉, ⌊2 * P⌋, natCarrier_frequencyWindow hP⟩

set_option maxHeartbeats 2600000 in
theorem frequencyWindow_inWindow {P : ℝ} (hP : 0 < P) :
    IntervalMean.InWindow (natCarrier (frequencyWindow P)) P := by
  intro n hn
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
  have hb := frequencyWindow_bounds hP.le hm
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

end

end Erdos287.ClassicalDI.MellinBudget
end

-- Adapted from Erdos287.DIMellin.Geometry
section
namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe BesselTransform DIBilinear DIAverage DoubleHeight

open scoped ComplexConjugate

set_option maxHeartbeats 1800000 in
lemma natCarrier_positive (J : Finset ℕ) (hn : ∀ n ∈ J, 0 < n) :
    ∀ n ∈ natCarrier J, 0 < n := by
  intro n hnJ
  rcases Finset.mem_image.mp hnJ with ⟨m, hm, rfl⟩
  change (0 : ℤ) < m
  exact_mod_cast hn m hm

end

end Erdos287.DIMellin
end

-- Adapted from Erdos287.DIMellin.Budget
section
namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory Set PairPrimeMoment DIBilinear DIAverage

set_option maxHeartbeats 2600000 in
def columnEnergy {U V : ℝ} (Q : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ) : ℝ :=
  ∑ q : coprimeDyadicPairs U V, ∑ n ∈ frequencyWindow Q, ‖B q n‖ ^ 2

set_option maxHeartbeats 2600000 in
lemma columnEnergy_nonneg {U V : ℝ} (Q : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ) : 0 ≤ columnEnergy Q B :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

end

end Erdos287.DIMellin
end

-- Adapted from Erdos287.DIMellin.FixedSource
section
namespace Erdos287.DIMellin

noncomputable section

open MeasureTheory PairPrimeMoment BesselTransform

set_option maxHeartbeats 1600000 in
def naturalSourceGain (τ P₀ P : ℝ) : ℝ := (1 + |τ|) ^ (12 : ℕ) * min 1 ((P₀ / P) ^ 2)

set_option maxHeartbeats 1600000 in
def fixedSourceCost (τ P₀ P : ℝ) : ℝ := Real.exp 1000000 * naturalSourceGain τ P₀ P

set_option maxHeartbeats 1600000 in
lemma naturalSourceGain_nonneg (τ P₀ P : ℝ) : 0 ≤ naturalSourceGain τ P₀ P := by unfold naturalSourceGain; positivity

set_option maxHeartbeats 1600000 in
lemma fixedSourceCost_nonneg (τ P₀ P : ℝ) : 0 ≤ fixedSourceCost τ P₀ P :=
  mul_nonneg (Real.exp_pos _).le (naturalSourceGain_nonneg _ _ _)

end

end Erdos287.DIMellin
end
