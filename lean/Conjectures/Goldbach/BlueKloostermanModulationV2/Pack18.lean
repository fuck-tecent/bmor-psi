import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack02
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack08
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack16

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 18 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/MaassPoincare/PeriodizationEnergy/Integral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

lemma energy_continuous {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F) : Continuous (energy F) :=
  Complex.continuous_re.comp (dirichletDensity_continuous hF hF)

lemma energy_heightSupport {F : UpperHalfPlane → ℂ} {b B : ℝ}
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    ∀ z, energy F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
  intro z hz
  by_cases hx : coordinateDerivative F z 1 = 0
  · by_cases hy : coordinateDerivative F z Complex.I = 0
    · exact False.elim (hz (by simp only [energy_eq, hx, hy, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), zero_add, mul_zero]))
    · exact StripEnergyDensity.coordinateDerivative_heightSupport hcut Complex.I z hy
  · exact StripEnergyDensity.coordinateDerivative_heightSupport hcut 1 z hx

lemma energy_periodic {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (k : ℤ) (z : UpperHalfPlane) :
    energy F ((k : ℝ) +ᵥ z) = energy F z := by
  simp only [energy_eq, UpperHalfPlane.vadd_im,
    StripEnergyDensity.coordinateDerivative_periodic hF hper]

lemma energy_integrableOn_strip {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    IntegrableOn (energy F) standardStrip := by
  have hc : IntegrableOn (fun z => (energy F z : ℂ)) standardStrip := by
    apply integrableOn_standardStrip_of_height_support (Complex.continuous_ofReal.comp (energy_continuous hF)) hb
    intro z hz
    exact energy_heightSupport hcut z (Complex.ofReal_ne_zero.mp hz)
  apply hc.re.congr
  filter_upwards [] with z
  exact Complex.ofReal_re (energy F z)

lemma energy_terms_hasFiniteSupport {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (z : UpperHalfPlane) :
    (fun q : CuspCoset N => energy F (cuspRepresentative q • z)).HasFiniteSupport := by
  apply (finite_height_ge hN z hb).subset
  intro q hq
  change b ≤ height q z
  rw [← PoincareBound.representative_height]
  exact (energy_heightSupport hcut _ hq).1

lemma energy_periodization_lintegral_le {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    (∫⁻ z in congruenceDomain N, ENNReal.ofReal (energy (PoincareBound.periodization N F) z)) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in standardStrip, ENNReal.ofReal (energy F z) := by
  have hM : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  have hpoint (z : UpperHalfPlane) : ENNReal.ofReal (energy (PoincareBound.periodization N F) z) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∑' q : CuspCoset N, ENNReal.ofReal (energy F (cuspRepresentative q • z)) := by
    have hh := ENNReal.ofReal_le_ofReal (energy_periodization_le hN hF hb (fun z hz => (hcut z hz).1) z)
    rwa [ENNReal.ofReal_mul hM, ENNReal.ofReal_tsum_of_nonneg (fun _ => energy_nonneg F _)
      (summable_of_hasFiniteSupport (energy_terms_hasFiniteSupport hN hb hcut z))] at hh
  calc
    _ ≤ ∫⁻ z in congruenceDomain N, ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∑' q : CuspCoset N, ENNReal.ofReal (energy F (cuspRepresentative q • z)) := lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        PoincareBound.lintegral_periodization _ ((energy_continuous hF).measurable.ennreal_ofReal)]
      intro g z
      obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation g
      rw [hk, energy_periodic hF hper]

lemma energy_periodization_integrable_and_integral_le {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    IntegrableOn (energy (PoincareBound.periodization N F)) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, energy (PoincareBound.periodization N F) z) ≤
        (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in standardStrip, energy F z := by
  have hsource := energy_integrableOn_strip hF hb hcut
  have hh := energy_periodization_lintegral_le hN hF hper hb hcut
  have hfinite : (∫⁻ z in congruenceDomain N, ENNReal.ofReal (energy (PoincareBound.periodization N F) z)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsource
      (Filter.Eventually.of_forall (fun _ => energy_nonneg F _))] at hh
    exact hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top ENNReal.ofReal_ne_top.lt_top)
  have htarget : IntegrableOn (energy (PoincareBound.periodization N F)) (congruenceDomain N) := by
    refine ⟨(energy_continuous (periodization_coordinateSmooth hN hF hb (fun z hz => (hcut z hz).1))).measurable.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in congruenceDomain N, ‖energy (PoincareBound.periodization N F) z‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (energy_nonneg _ _)] using hfinite
  refine ⟨htarget, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal htarget
      (Filter.Eventually.of_forall (fun _ => energy_nonneg _ _)),
    ← ofReal_integral_eq_lintegral_ofReal hsource
      (Filter.Eventually.of_forall (fun _ => energy_nonneg F _))] at hh
  have hM : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  rw [← ENNReal.ofReal_mul hM] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (integral_nonneg (fun _ => energy_nonneg F _)))).mp hh

end

end Erdos287.MaassPoincare.PeriodizationEnergy
end
end

-- Source: Erdos287/MaassPoincare/PeriodizationEnergy/Domain.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set
open scoped ContDiff MatrixGroups ENNReal

noncomputable section

lemma periodic_eq_of_cosetRow_eq {F : UpperHalfPlane → ℂ}
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {g h : SL(2, ℤ)} (he : cosetRow g = cosetRow h) (z : UpperHalfPlane) :
    F (g • z) = F (h • z) := by
  obtain ⟨k, hk⟩ := exists_translation_of_cosetRow_eq he
  rw [hk, hper]

def periodicTerm {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (q : CuspCoset N) (z : UpperHalfPlane) : ℂ :=
  Quotient.lift (fun g : CongruenceSubgroup.Gamma0 N => F (g.val • z))
    (fun _g _h he => periodic_eq_of_cosetRow_eq hper he z) q

lemma periodicTerm_eq {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (q : CuspCoset N) (z : UpperHalfPlane) :
    periodicTerm hper q z = F (cuspRepresentative q • z) := by
  rw [cuspRepresentative_smul]
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

lemma periodization_invariant_gamma {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    (a : CongruenceSubgroup.Gamma0 N) (z : UpperHalfPlane) :
    PoincareBound.periodization N F (a.val • z) = PoincareBound.periodization N F z := by
  have he (q : CuspCoset N) : periodicTerm hper q (a.val • z) = periodicTerm hper (rightEquiv a q) z := by
    induction q using Quotient.inductionOn with | h g =>
      change F (g.val • (a.val • z)) = F ((g * a).val • z)
      rw [← mul_smul]
      rfl
  unfold PoincareBound.periodization
  simp_rw [← periodicTerm_eq hper, he]
  exact (rightEquiv a).tsum_eq _

lemma periodization_memLp {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    MemLp (PoincareBound.periodization N F) 2 (volume.restrict (congruenceDomain N)) := by
  have hPs := periodization_coordinateSmooth hN hF hb (fun z hz => (hcut z hz).1)
  apply (memLp_two_iff_integrable_sq_norm hPs.continuous.measurable.aestronglyMeasurable).mpr
  refine ⟨(hPs.continuous.norm.pow 2).measurable.aestronglyMeasurable, ?_⟩
  have hsource : IntegrableOn (fun z => ‖F z‖ ^ 2) standardStrip := by
    have hc : IntegrableOn (fun z => ((‖F z‖ ^ 2 : ℝ) : ℂ)) standardStrip := by
      apply integrableOn_standardStrip_of_height_support
        (Complex.continuous_ofReal.comp (hF.continuous.norm.pow 2)) hb
      intro z hz
      apply hcut z
      intro h
      apply hz
      change ((‖F z‖ ^ 2 : ℝ) : ℂ) = 0
      simp only [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero]
    apply hc.re.congr
    filter_upwards [] with z
    exact Complex.ofReal_re _
  have hbnd := PoincareBound.periodization_lintegral_sq_le hN hF.continuous.measurable
    (fun g z => by
      obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation g
      rw [hk, hper]) hb (fun z hz => (hcut z hz).1)
  rw [← ofReal_integral_eq_lintegral_ofReal hsource
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))] at hbnd
  have hfin := hbnd.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top ENNReal.ofReal_ne_top.lt_top)
  change (∫⁻ z in congruenceDomain N, ‖‖PoincareBound.periodization N F z‖ ^ 2‖ₑ) < ⊤
  simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hfin

def smoothPeriodization {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) : smoothL2Domain N :=
  ⟨PoincareBound.periodization N F,
    invariant_effective_of_gamma (periodization_invariant_gamma hper),
    periodization_coordinateSmooth hN hF hb (fun z hz => (hcut z hz).1),
    periodization_memLp hN hF hper hb hcut⟩

lemma smoothPeriodization_finite_energy {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    IntegrableOn (energy (smoothPeriodization hN hF hper hb hcut).val) (congruenceDomain N) :=
  (energy_periodization_integrable_and_integral_le hN hF hper hb hcut).1

end

end Erdos287.MaassPoincare.PeriodizationEnergy
end
end

-- Source: Erdos287/MaassPoincare/FormJet/Basic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.FormJet

open MeasureTheory Set
open scoped ContDiff

noncomputable section

abbrev GradientLp (N : ℕ) := Lp ℂ 2 (volume.restrict (congruenceDomain N))

abbrev Hilbert (N : ℕ) := WithLp 2
  (Lp ℂ 2 (quotientArea N) × WithLp 2 (GradientLp N × GradientLp N))

def weightedDerivative (F : UpperHalfPlane → ℂ) (d : ℂ) (z : UpperHalfPlane) : ℂ :=
  z.im • coordinateDerivative F z d

lemma norm_weightedDerivative_sq (F : UpperHalfPlane → ℂ) (d : ℂ) (z : UpperHalfPlane) :
    ‖weightedDerivative F d z‖ ^ 2 = z.im ^ 2 * ‖coordinateDerivative F z d‖ ^ 2 := by
  rw [weightedDerivative, norm_smul, Real.norm_eq_abs, abs_of_pos z.im_pos, mul_pow]

lemma energy_eq_weightedDerivative_sq (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    PeriodizationEnergy.energy F z =
      ‖weightedDerivative F 1 z‖ ^ 2 + ‖weightedDerivative F Complex.I z‖ ^ 2 := by
  rw [PeriodizationEnergy.energy_eq, norm_weightedDerivative_sq, norm_weightedDerivative_sq]
  ring

lemma weightedDerivative_continuous {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F) (d : ℂ) :
    Continuous (weightedDerivative F d) :=
  UpperHalfPlane.continuous_im.smul (hF.coordinateDerivative_continuous.clm_apply continuous_const)

lemma weightedDerivative_memLp {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    MemLp (weightedDerivative F.val d) 2 (volume.restrict (congruenceDomain N)) := by
  apply (memLp_two_iff_integrable_sq_norm (weightedDerivative_continuous F.property.2.1 d).measurable.aestronglyMeasurable).mpr
  apply hE.mono' ((weightedDerivative_continuous F.property.2.1 d).norm.pow 2).measurable.aestronglyMeasurable
  filter_upwards [] with z
  change ‖‖weightedDerivative F.val d z‖ ^ 2‖ ≤ PeriodizationEnergy.energy F.val z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_weightedDerivative_sq, PeriodizationEnergy.energy_eq]
  rcases hd with rfl | rfl
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

def gradientLp {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) : GradientLp N :=
  (weightedDerivative_memLp F hE d hd).toLp (weightedDerivative F.val d)

lemma gradientLp_coe_ae {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    gradientLp F hE d hd =ᵐ[volume.restrict (congruenceDomain N)] weightedDerivative F.val d :=
  (weightedDerivative_memLp F hE d hd).coeFn_toLp

def jet {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)) : Hilbert N :=
  WithLp.toLp 2 (smoothL2Embedding N F,
    WithLp.toLp 2 (gradientLp F hE 1 (Or.inl rfl), gradientLp F hE Complex.I (Or.inr rfl)))

lemma jet_congr {N : ℕ} {F G : smoothL2Domain N} (h : F = G)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N)) : jet F hF = jet G hG := by
  subst G
  rfl

lemma gradientLp_norm_sq {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    ‖gradientLp F hE d hd‖ ^ 2 =
      ∫ z in congruenceDomain N, ‖weightedDerivative F.val d z‖ ^ 2 := by
  rw [PoincareBound.l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [gradientLp_coe_ae F hE d hd] with z hz
  rw [hz]

lemma jet_norm_sq {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)) :
    ‖jet F hE‖ ^ 2 = ‖smoothL2Embedding N F‖ ^ 2 +
      ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  have hx := (memLp_two_iff_integrable_sq_norm
    (weightedDerivative_continuous F.property.2.1 1).measurable.aestronglyMeasurable).mp
      (weightedDerivative_memLp F hE 1 (Or.inl rfl))
  have hy := (memLp_two_iff_integrable_sq_norm
    (weightedDerivative_continuous F.property.2.1 Complex.I).measurable.aestronglyMeasurable).mp
      (weightedDerivative_memLp F hE Complex.I (Or.inr rfl))
  simp only [jet, WithLp.prod_norm_sq_eq_of_L2]
  change ‖smoothL2Embedding N F‖ ^ 2 +
    (‖gradientLp F hE 1 (Or.inl rfl)‖ ^ 2 + ‖gradientLp F hE Complex.I (Or.inr rfl)‖ ^ 2) = _
  rw [gradientLp_norm_sq, gradientLp_norm_sq, ← integral_add hx hy]
  congr 1
  apply setIntegral_congr_fun (isOpen_congruenceDomain N).measurableSet
  intro z hz
  change ‖weightedDerivative F.val 1 z‖ ^ 2 + ‖weightedDerivative F.val Complex.I z‖ ^ 2 =
    PeriodizationEnergy.energy F.val z
  rw [norm_weightedDerivative_sq, norm_weightedDerivative_sq, PeriodizationEnergy.energy_eq]
  ring

end

end Erdos287.MaassPoincare.FormJet
end
end

-- Source: Erdos287/MaassPoincare/FormJet/Linearity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.FormJet

open MeasureTheory

noncomputable section

lemma weightedDerivative_add {F G : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hG : CoordinateSmooth G) (d : ℂ) (z : UpperHalfPlane) :
    weightedDerivative (F + G) d z = weightedDerivative F d z + weightedDerivative G d z := by
  simp only [weightedDerivative, coordinateDerivative_add hF hG, add_apply, smul_add]

lemma weightedDerivative_sub {F G : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hG : CoordinateSmooth G) (d : ℂ) (z : UpperHalfPlane) :
    weightedDerivative (F - G) d z = weightedDerivative F d z - weightedDerivative G d z := by
  simp only [weightedDerivative, StripEnergyDensity.coordinateDerivative_sub hF hG, sub_apply, smul_sub]

lemma weightedDerivative_smul {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (c d : ℂ) (z : UpperHalfPlane) :
    weightedDerivative (c • F) d z = c • weightedDerivative F d z := by
  simp only [weightedDerivative, coordinateDerivative_smul hF c, smul_apply]
  exact smul_comm _ _ _

lemma gradientLp_add {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N))
    (hFG : IntegrableOn (PeriodizationEnergy.energy (F + G).val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    gradientLp (F + G) hFG d hd = gradientLp F hF d hd + gradientLp G hG d hd := by
  apply Lp.ext
  filter_upwards [gradientLp_coe_ae (F + G) hFG d hd, gradientLp_coe_ae F hF d hd,
    gradientLp_coe_ae G hG d hd, Lp.coeFn_add (gradientLp F hF d hd) (gradientLp G hG d hd)] with z hz hFz hGz hsum
  rw [hz, hsum, Pi.add_apply, hFz, hGz]
  exact weightedDerivative_add F.property.2.1 G.property.2.1 d z

lemma gradientLp_sub {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N))
    (hFG : IntegrableOn (PeriodizationEnergy.energy (F - G).val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    gradientLp (F - G) hFG d hd = gradientLp F hF d hd - gradientLp G hG d hd := by
  apply Lp.ext
  filter_upwards [gradientLp_coe_ae (F - G) hFG d hd, gradientLp_coe_ae F hF d hd,
    gradientLp_coe_ae G hG d hd, Lp.coeFn_sub (gradientLp F hF d hd) (gradientLp G hG d hd)] with z hz hFz hGz hsum
  rw [hz, hsum, Pi.sub_apply, hFz, hGz]
  exact weightedDerivative_sub F.property.2.1 G.property.2.1 d z

lemma gradientLp_smul {N : ℕ} (F : smoothL2Domain N) (c : ℂ)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hcF : IntegrableOn (PeriodizationEnergy.energy (c • F).val) (congruenceDomain N))
    (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
    gradientLp (c • F) hcF d hd = c • gradientLp F hF d hd := by
  apply Lp.ext
  filter_upwards [gradientLp_coe_ae (c • F) hcF d hd, gradientLp_coe_ae F hF d hd,
    Lp.coeFn_smul c (gradientLp F hF d hd)] with z hz hFz hsum
  rw [hz, hsum, Pi.smul_apply, hFz]
  exact weightedDerivative_smul F.property.2.1 c d z

lemma jet_add {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N))
    (hFG : IntegrableOn (PeriodizationEnergy.energy (F + G).val) (congruenceDomain N)) :
    jet (F + G) hFG = jet F hF + jet G hG := by
  unfold jet
  rw [map_add, gradientLp_add F G hF hG hFG, gradientLp_add F G hF hG hFG]
  rfl

lemma jet_sub {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N))
    (hFG : IntegrableOn (PeriodizationEnergy.energy (F - G).val) (congruenceDomain N)) :
    jet (F - G) hFG = jet F hF - jet G hG := by
  unfold jet
  rw [map_sub, gradientLp_sub F G hF hG hFG, gradientLp_sub F G hF hG hFG]
  rfl

lemma jet_smul {N : ℕ} (F : smoothL2Domain N) (c : ℂ)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hcF : IntegrableOn (PeriodizationEnergy.energy (c • F).val) (congruenceDomain N)) :
    jet (c • F) hcF = c • jet F hF := by
  unfold jet
  rw [map_smul, gradientLp_smul F c hF hcF, gradientLp_smul F c hF hcF]
  rfl

lemma energy_integrable_sub {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N)) :
    IntegrableOn (PeriodizationEnergy.energy (F - G).val) (congruenceDomain N) := by
  have hm (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
      MemLp (weightedDerivative (F - G).val d) 2 (volume.restrict (congruenceDomain N)) := by
    apply ((weightedDerivative_memLp F hF d hd).sub (weightedDerivative_memLp G hG d hd)).ae_eq
    filter_upwards [] with z
    exact (weightedDerivative_sub F.property.2.1 G.property.2.1 d z).symm
  have hx := (memLp_two_iff_integrable_sq_norm
    (weightedDerivative_continuous (F - G).property.2.1 1).measurable.aestronglyMeasurable).mp (hm 1 (Or.inl rfl))
  have hy := (memLp_two_iff_integrable_sq_norm
    (weightedDerivative_continuous (F - G).property.2.1 Complex.I).measurable.aestronglyMeasurable).mp (hm Complex.I (Or.inr rfl))
  apply (hx.add hy).congr
  filter_upwards [] with z
  exact (energy_eq_weightedDerivative_sq (F - G).val z).symm

lemma dist_jet_sq {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N)) :
    dist (jet F hF) (jet G hG) ^ 2 =
      ‖smoothL2Embedding N F - smoothL2Embedding N G‖ ^ 2 +
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy (F - G).val z := by
  rw [dist_eq_norm, ← jet_sub F G hF hG (energy_integrable_sub F G hF hG), jet_norm_sq, map_sub]

end

end Erdos287.MaassPoincare.FormJet
end
end

-- Source: Erdos287/MaassPoincare/FormJet/Core.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.FormJet

open MeasureTheory Set

noncomputable section

variable {N : ℕ} (hN : 0 < N)

lemma core_green (x : (surfacePositiveCore hN).FormCore) :
    ((surfacePositiveCore hN).coreInclusion x, (surfacePositiveCore hN).coreOperator x) ∈ greenPairs N :=
  poincareCoreGraph_le_greenPairs hN (poincareCoreOperator_mem_graph hN x)

def coreSmooth (x : (surfacePositiveCore hN).FormCore) : smoothL2Domain N :=
  (core_green hN x).choose

lemma coreSmooth_spec (x : (surfacePositiveCore hN).FormCore) :
    (surfacePositiveCore hN).coreInclusion x = smoothL2Embedding N (coreSmooth hN x) ∧
      ∀ F : smoothL2Domain N,
        IntegrableOn (dirichletDensity (coreSmooth hN x).val F.val) (congruenceDomain N) ∧
        inner ℂ (smoothL2Embedding N F) ((surfacePositiveCore hN).coreOperator x) =
          ∫ z in congruenceDomain N, dirichletDensity (coreSmooth hN x).val F.val z :=
  (core_green hN x).choose_spec

@[simp] lemma coreSmooth_embedding (x : (surfacePositiveCore hN).FormCore) :
    smoothL2Embedding N (coreSmooth hN x) = (surfacePositiveCore hN).coreInclusion x :=
  (coreSmooth_spec hN x).1.symm

def coreSmoothMap : (surfacePositiveCore hN).FormCore →ₗ[ℂ] smoothL2Domain N where
  toFun := coreSmooth hN
  map_add' x y := by
    apply smoothL2Embedding_injective N
    simp only [map_add, coreSmooth_embedding]
  map_smul' c x := by
    apply smoothL2Embedding_injective N
    simp only [map_smul, coreSmooth_embedding, RingHom.id_apply]

lemma coreSmooth_energy (x : (surfacePositiveCore hN).FormCore) :
    IntegrableOn (PeriodizationEnergy.energy (coreSmooth hN x).val) (congruenceDomain N) :=
  ((coreSmooth_spec hN x).2 (coreSmooth hN x)).1.re

lemma coreSmooth_norm_sq (x : (surfacePositiveCore hN).FormCore) :
    ‖x‖ ^ 2 = ‖smoothL2Embedding N (coreSmooth hN x)‖ ^ 2 +
      ∫ z in congruenceDomain N, PeriodizationEnergy.energy (coreSmooth hN x).val z := by
  have hgreen := (coreSmooth_spec hN x).2 (coreSmooth hN x)
  have he : RCLike.re (inner ℂ ((surfacePositiveCore hN).coreOperator x)
      ((surfacePositiveCore hN).coreInclusion x)) =
      ∫ z in congruenceDomain N, PeriodizationEnergy.energy (coreSmooth hN x).val z := by
    rw [inner_re_symm, ← coreSmooth_embedding hN x, hgreen.2, ← integral_re hgreen.1]
    rfl
  have hn := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [HilbertResolvent.PositiveCore.formCore_inner, HilbertResolvent.PositiveCore.formInner,
    map_add, inner_self_eq_norm_sq, he, ← coreSmooth_embedding hN x] at hn
  exact hn.symm

def coreJet : (surfacePositiveCore hN).FormCore →ₗᵢ[ℂ] Hilbert N where
  toFun x := jet (coreSmooth hN x) (coreSmooth_energy hN x)
  map_add' x y := by
    have he : coreSmooth hN (x + y) = coreSmooth hN x + coreSmooth hN y := (coreSmoothMap hN).map_add x y
    simp only [he]
    exact jet_add _ _ _ _ _
  map_smul' c x := by
    have he : coreSmooth hN (c • x) = c • coreSmooth hN x := (coreSmoothMap hN).map_smul c x
    simp only [he]
    exact jet_smul _ _ _ _
  norm_map' x := by
    change ‖jet (coreSmooth hN x) (coreSmooth_energy hN x)‖ = ‖x‖
    have he := jet_norm_sq (coreSmooth hN x) (coreSmooth_energy hN x)
    rw [← coreSmooth_norm_sq hN x] at he
    nlinarith [norm_nonneg (jet (coreSmooth hN x) (coreSmooth_energy hN x)), norm_nonneg x]

def completionJet : SurfaceFormDomain hN →ₗᵢ[ℂ] Hilbert N := (coreJet hN).fromCompletion

@[simp] lemma completionJet_coe (x : (surfacePositiveCore hN).FormCore) :
    completionJet hN (x : SurfaceFormDomain hN) = coreJet hN x :=
  (coreJet hN).fromCompletion_apply_coe x

lemma coreJet_closure_subset_completion_range :
    closure (Set.range (coreJet hN)) ⊆ Set.range (completionJet hN) := by
  apply closure_minimal
  · rintro _ ⟨x, rfl⟩
    exact ⟨(x : SurfaceFormDomain hN), completionJet_coe hN x⟩
  · exact (completionJet hN).isometry.isClosedEmbedding.isClosed_range

def valueMap (N : ℕ) : Hilbert N →L[ℂ] Lp ℂ 2 (quotientArea N) where
  toLinearMap := WithLp.fstₗ 2 ℂ _ _
  cont := WithLp.continuous_fst 2 _ _

@[simp] lemma valueMap_jet {N : ℕ} (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)) :
    valueMap N (jet F hE) = smoothL2Embedding N F := rfl

lemma valueMap_completionJet (v : SurfaceFormDomain hN) :
    valueMap N (completionJet hN v) = (surfaceEnergyEmbedding hN).j v := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq ((valueMap N).continuous.comp (completionJet hN).continuous)
      (surfaceEnergyEmbedding hN).j.continuous
  · intro x
    rw [completionJet_coe]
    change valueMap N (jet (coreSmooth hN x) (coreSmooth_energy hN x)) =
      (surfacePositiveCore hN).inclusion (x : SurfaceFormDomain hN)
    rw [valueMap_jet, coreSmooth_embedding, HilbertResolvent.PositiveCore.inclusion_coe]

lemma exists_formLift_of_jet_mem_closure (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hclosure : jet F hE ∈ closure (Set.range (coreJet hN))) :
    ∃ v : SurfaceFormDomain hN, (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N F ∧
      completionJet hN v = jet F hE ∧
      ‖v‖ ^ 2 = ‖smoothL2Embedding N F‖ ^ 2 +
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  obtain ⟨v, hv⟩ := coreJet_closure_subset_completion_range hN hclosure
  refine ⟨v, ?_, hv, ?_⟩
  · rw [← valueMap_completionJet hN v, hv, valueMap_jet]
  · rw [← (completionJet hN).norm_map v, hv, jet_norm_sq]

lemma exists_formLift_of_jet_approximation (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ x : (surfacePositiveCore hN).FormCore,
      dist (jet F hE) (coreJet hN x) < ε) :
    ∃ v : SurfaceFormDomain hN, (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N F ∧
      completionJet hN v = jet F hE ∧
      ‖v‖ ^ 2 = ‖smoothL2Embedding N F‖ ^ 2 +
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  apply exists_formLift_of_jet_mem_closure hN F hE
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx⟩ := happrox ε hε
  exact ⟨coreJet hN x, Set.mem_range_self x, hx⟩

end

end Erdos287.MaassPoincare.FormJet
end
end

-- Source: Erdos287/MaassPoincare/PeriodizationEnergy/FormBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set

noncomputable section

lemma norm_smoothEmbedding_sub_sq {N : ℕ} (F G : smoothL2Domain N) :
    ‖smoothL2Embedding N F - smoothL2Embedding N G‖ ^ 2 =
      ∫ z in congruenceDomain N, ‖F.val z - G.val z‖ ^ 2 := by
  rw [← map_sub, norm_sq_eq_re_inner (𝕜 := ℂ), smoothL2Embedding_inner]
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [integral_complex_ofReal]
  change (↑(∫ z in congruenceDomain N, ‖(F - G).val z‖ ^ 2) : ℂ).re = _
  rw [Complex.ofReal_re]
  rfl

def surfaceFormError {N : ℕ} (F G : smoothL2Domain N) : ℝ :=
  ‖smoothL2Embedding N F - smoothL2Embedding N G‖ ^ 2 +
    ∫ z in congruenceDomain N, energy (F - G).val z

lemma surfaceFormError_smoothPeriodization_le {N : ℕ} (hN : 0 < N) {F G : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hG : CoordinateSmooth G)
    (hFp : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    (hGp : ∀ k : ℤ, ∀ z, G ((k : ℝ) +ᵥ z) = G z)
    {b B : ℝ} (hb : 0 < b)
    (hFc : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (hGc : ∀ z, G z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    surfaceFormError (smoothPeriodization hN hF hFp hb hFc) (smoothPeriodization hN hG hGp hb hGc) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * StripEnergyDensity.stripFormError F G := by
  have hFi : ∀ (h : effectiveInfinity N) z, F (h • z) = F z := by
    intro h z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
    rw [hk, hFp]
  have hGi : ∀ (h : effectiveInfinity N) z, G (h • z) = G z := by
    intro h z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
    rw [hk, hGp]
  have hL := periodization_difference_integral_norm_sq_le hN hF.continuous hG.continuous hFi hGi hb hFc hGc
    (periodization_memLp hN hF hFp hb hFc) (periodization_memLp hN hG hGp hb hGc)
  have hD : CoordinateSmooth (F - G) := fun z => (hF z).sub (hG z)
  have hDp : ∀ k : ℤ, ∀ z, (F - G) ((k : ℝ) +ᵥ z) = (F - G) z := by
    intro k z
    simp only [Pi.sub_apply, hFp, hGp]
  have hDc : ∀ z, (F - G) z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
    intro z hz
    by_cases hFz : F z = 0
    · exact hGc z (by simpa only [Pi.sub_apply, hFz, zero_sub, neg_ne_zero] using hz)
    · exact hFc z hFz
  have hE := (energy_periodization_integrable_and_integral_le hN hD hDp hb hDc).2
  have heq := periodization_sub hN F G hb (fun z hz => (hFc z hz).1) (fun z hz => (hGc z hz).1)
  rw [heq] at hE
  change (∫ z in congruenceDomain N, energy ((smoothPeriodization hN hF hFp hb hFc -
    smoothPeriodization hN hG hGp hb hGc).val) z) ≤ _ at hE
  rw [surfaceFormError, norm_smoothEmbedding_sub_sq]
  change (∫ z in congruenceDomain N, ‖PoincareBound.periodization N F z - PoincareBound.periodization N G z‖ ^ 2) +
    (∫ z in congruenceDomain N, energy (PoincareBound.periodization N F - PoincareBound.periodization N G) z) ≤ _
  calc
    _ ≤ (1 + Real.pi / ((N : ℝ) * b)) * (∫ z in standardStrip, ‖F z - G z‖ ^ 2) +
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in standardStrip, energy (F - G) z := add_le_add hL hE
    _ = _ := by rw [StripEnergyDensity.stripFormError]; simp only [energy]; ring

end

end Erdos287.MaassPoincare.PeriodizationEnergy
end
end

-- Source: Erdos287/MaassPoincare/PeriodizationEnergy/FormClosure.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

variable {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)

def partialPeriodization (I : Finset ℤ) : smoothL2Domain N :=
  smoothPeriodization hN (StripEnergyDensity.partialSum_coordinateSmooth hF hb hcut I)
    (StripEnergyDensity.partialSum_periodic I F) hb (StripEnergyDensity.partialSum_heightSupport hcut I)

lemma partialPeriodization_core (I : Finset ℤ) :
    ∃ x : (surfacePositiveCore hN).FormCore,
      FormJet.coreSmooth hN x = partialPeriodization hN hF hb hcut I := by
  let φ := StripEnergyDensity.coefficient F
  have hφ (n : ℤ) (_hn : n ∈ I) : ContDiff ℝ ∞ (φ n) :=
    StripEnergyDensity.coefficient_contDiff hF hb hcut n
  have hφc (n : ℤ) (_hn : n ∈ I) : ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B :=
    StripEnergyDensity.coefficient_heightSupport hcut n
  let C := PoincareBound.combinationL2 hN I (fun _ => 1) φ (fun n hn => (hφ n hn).continuous) hb hφc
  let G := partialPeriodization hN hF hb hcut I
  have hraw : G.val = PoincareBound.seriesCombination N I (fun _ => 1) φ := by
    funext z
    change PoincareBound.periodization N (StripEnergyDensity.partialSum I F) z = _
    rw [PoincareBound.seriesCombination_eq_periodization hN I (fun _ => 1) φ hb
      (fun n hn y hy => (hφc n hn y hy).1) z,
      StripEnergyDensity.partialSum_eq_seedCombination]
  have hemb : smoothL2Embedding N G = C := by
    have hn := norm_smooth_sub_combination_sq hN G I (fun _ => 1) φ
      (fun n hn => (hφ n hn).continuous) hb hφc
    rw [hraw] at hn
    simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero] at hn
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (smoothL2Embedding N G - C)]
  have hmem := combinationL2_mem_poincareCoreDomain hN I (fun _ => 1) φ hφ hb hφc
  change C ∈ (poincareCoreOperator hN).domain at hmem
  rw [← hemb] at hmem
  have hmem' : smoothL2Embedding N G ∈ (surfacePositiveCore hN).operator.domain := hmem
  let x : (surfacePositiveCore hN).FormCore := ⟨smoothL2Embedding N G, hmem'⟩
  refine ⟨x, ?_⟩
  apply smoothL2Embedding_injective N
  simpa only [x, HilbertResolvent.PositiveCore.coreInclusion] using! FormJet.coreSmooth_embedding hN x

lemma smoothPeriodization_mem_formDomain
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) :
    ∃ v : SurfaceFormDomain hN,
      (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N (smoothPeriodization hN hF hper hb hcut) ∧
      FormJet.completionJet hN v = FormJet.jet (smoothPeriodization hN hF hper hb hcut)
        (smoothPeriodization_finite_energy hN hF hper hb hcut) ∧
      ‖v‖ ^ 2 = ‖smoothL2Embedding N (smoothPeriodization hN hF hper hb hcut)‖ ^ 2 +
        ∫ z in congruenceDomain N, energy (smoothPeriodization hN hF hper hb hcut).val z := by
  apply FormJet.exists_formLift_of_jet_approximation hN _ (smoothPeriodization_finite_energy hN hF hper hb hcut)
  intro ε hε
  let M := 1 + Real.pi / ((N : ℝ) * b)
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < ε ^ 2 / M := div_pos (sq_pos_of_pos hε) hM
  obtain ⟨I, hI⟩ := ((StripEnergyDensity.stripFormError_partialSum_tendsto hF hper hb hcut).eventually
    (gt_mem_nhds hδ)).exists
  obtain ⟨x, hx⟩ := partialPeriodization_core hN hF hb hcut I
  refine ⟨x, ?_⟩
  have heq : FormJet.coreJet hN x = FormJet.jet (partialPeriodization hN hF hb hcut I)
      (smoothPeriodization_finite_energy hN
        (StripEnergyDensity.partialSum_coordinateSmooth hF hb hcut I)
        (StripEnergyDensity.partialSum_periodic I F) hb (StripEnergyDensity.partialSum_heightSupport hcut I)) := by
    change FormJet.jet (FormJet.coreSmooth hN x) (FormJet.coreSmooth_energy hN x) = _
    exact FormJet.jet_congr hx _ _
  rw [heq]
  have hsq := FormJet.dist_jet_sq (smoothPeriodization hN hF hper hb hcut)
    (partialPeriodization hN hF hb hcut I)
    (smoothPeriodization_finite_energy hN hF hper hb hcut)
    (smoothPeriodization_finite_energy hN
      (StripEnergyDensity.partialSum_coordinateSmooth hF hb hcut I)
      (StripEnergyDensity.partialSum_periodic I F) hb (StripEnergyDensity.partialSum_heightSupport hcut I))
  have hbound := surfaceFormError_smoothPeriodization_le hN hF
    (StripEnergyDensity.partialSum_coordinateSmooth hF hb hcut I) hper
    (StripEnergyDensity.partialSum_periodic I F) hb hcut (StripEnergyDensity.partialSum_heightSupport hcut I)
  have hsmall := mul_lt_mul_of_pos_left hI hM
  rw [mul_div_cancel₀ _ hM.ne'] at hsmall
  change M * StripEnergyDensity.stripFormError F (StripEnergyDensity.partialSum I F) < ε ^ 2 at hsmall
  have hless : surfaceFormError (smoothPeriodization hN hF hper hb hcut)
      (partialPeriodization hN hF hb hcut I) < ε ^ 2 := hbound.trans_lt hsmall
  change _ = surfaceFormError _ _ at hsq
  rw [← hsq] at hless
  nlinarith

end

end Erdos287.MaassPoincare.PeriodizationEnergy
end
end

-- Source: Erdos287/MaassPoincare/PeriodizationEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin

end

-- Source: Erdos287/MaassPoincare/CuspTransport/NormalizedSeed.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

def normalizedSeed {N : ℕ} (F : smoothL2Domain N) (χ : ℝ → ℝ) (z : UpperHalfPlane) : ℂ :=
  seed 0 (fun y => (χ y : ℂ)) z * F.val z / series N 0 (fun y => (χ y : ℂ)) z

lemma normalizedSeed_heightSupport {N : ℕ} (F : smoothL2Domain N) {χ : ℝ → ℝ}
    {a A : ℝ} (hcut : ∀ y, χ y ≠ 0 → a ≤ y ∧ y ≤ A) :
    ∀ z, normalizedSeed F χ z ≠ 0 → a ≤ z.im ∧ z.im ≤ A := by
  intro z hz
  apply hcut z.im
  intro hzero
  apply hz
  simp only [normalizedSeed, seed, hzero, Complex.ofReal_zero, zero_mul, zero_div]

lemma normalizedSeed_periodic {N : ℕ} (F : smoothL2Domain N) (χ : ℝ → ℝ) (k : ℤ) (z : UpperHalfPlane) :
    normalizedSeed F χ ((k : ℝ) +ᵥ z) = normalizedSeed F χ z := by
  have hF := invariant_gamma_of_effective F.property.1 (translation N k) z
  have hS := series_invariant 0 (fun y => (χ y : ℂ)) (translation N k) z
  have hact : (translation N k).val • z = (k : ℝ) +ᵥ z := UpperHalfPlane.modular_T_zpow_smul z k
  rw [hact] at hF hS
  rw [normalizedSeed, seed_translate, hF, hS]
  rfl

lemma normalizedSeed_coordinateSmooth {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {a A : ℝ} (ha : 0 < a)
    (hcut : ∀ y, χ y ≠ 0 → a ≤ y ∧ y ≤ A)
    (hcover : ∀ z, F.val z ≠ 0 → 1 ≤ (series N 0 (fun y => (χ y : ℂ)) z).re) :
    CoordinateSmooth (normalizedSeed F χ) := by
  let φ : ℝ → ℂ := fun y => (χ y : ℂ)
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hχ
  have hφcut : ∀ y, φ y ≠ 0 → a ≤ y := fun y hy => (hcut y (Complex.ofReal_ne_zero.mp hy)).1
  have hSs : CoordinateSmooth (series N 0 φ) :=
    fun z => series_coordinate_contDiffAt hN 0 hφ ha hφcut z.im_pos
  intro z
  by_cases hS : series N 0 φ z = 0
  · apply contDiffAt_const.congr_of_eventuallyEq
    have hcont : ContinuousAt (fun w : ℂ => (series N 0 φ (UpperHalfPlane.ofComplex w)).re) (z : ℂ) :=
      Complex.continuous_re.continuousAt.comp (hSs z).continuousAt
    have hlt : (series N 0 φ (UpperHalfPlane.ofComplex (z : ℂ))).re < 1 := by
      rw [UpperHalfPlane.ofComplex_apply, hS, Complex.zero_re]
      norm_num
    filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with w hw
    change normalizedSeed F χ (UpperHalfPlane.ofComplex w) = 0
    have hF0 : F.val (UpperHalfPlane.ofComplex w) = 0 := by
      by_contra hn
      exact (not_le_of_gt hw) (hcover _ hn)
    simp only [normalizedSeed, hF0, mul_zero, zero_div]
  · have hden : series N 0 φ (UpperHalfPlane.ofComplex (z : ℂ)) ≠ 0 := by
      simpa only [UpperHalfPlane.ofComplex_apply] using hS
    change ContDiffAt ℝ ∞ (fun w : ℂ => seed 0 φ (UpperHalfPlane.ofComplex w) *
      F.val (UpperHalfPlane.ofComplex w) / series N 0 φ (UpperHalfPlane.ofComplex w)) (z : ℂ)
    have hnum : ContDiffAt ℝ ∞ (fun w : ℂ => seed 0 φ (UpperHalfPlane.ofComplex w) *
        F.val (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
      (seed_coordinate_contDiffAt 0 hφ z).mul (F.property.2.1 z)
    simpa only [div_eq_mul_inv, Pi.inv_apply] using! hnum.mul ((hSs z).inv hden)

lemma periodization_normalizedSeed {N : ℕ} (_hN : 0 < N) (F : smoothL2Domain N)
    {χ : ℝ → ℝ} {a A : ℝ} (_ha : 0 < a)
    (_hcut : ∀ y, χ y ≠ 0 → a ≤ y ∧ y ≤ A)
    (hcover : ∀ z, F.val z ≠ 0 → 1 ≤ (series N 0 (fun y => (χ y : ℂ)) z).re) :
    PoincareBound.periodization N (normalizedSeed F χ) = F.val := by
  funext z
  let S := series N 0 (fun y => (χ y : ℂ)) z
  have hFq (q : CuspCoset N) : F.val (cuspRepresentative q • z) = F.val z := by
    rw [cuspRepresentative_smul]
    exact invariant_gamma_of_effective F.property.1 (representative q) z
  have hSq (q : CuspCoset N) : series N 0 (fun y => (χ y : ℂ)) (cuspRepresentative q • z) = S := by
    rw [cuspRepresentative_smul]
    exact series_invariant 0 (fun y => (χ y : ℂ)) (representative q) z
  have hterm (q : CuspCoset N) : seed 0 (fun y => (χ y : ℂ)) (cuspRepresentative q • z) =
      term 0 (fun y => (χ y : ℂ)) q z := by
    rw [term_representative, cuspRepresentative_smul]
  have he : PoincareBound.periodization N (normalizedSeed F χ) z = S * (F.val z / S) := by
    change (∑' q : CuspCoset N,
      seed 0 (fun y => (χ y : ℂ)) (cuspRepresentative q • z) * F.val (cuspRepresentative q • z) /
        series N 0 (fun y => (χ y : ℂ)) (cuspRepresentative q • z)) = _
    simp_rw [hFq, hSq, mul_div_assoc, hterm]
    rw [tsum_mul_right]
    rfl
  rw [he]
  by_cases hF : F.val z = 0
  · rw [hF, zero_div, mul_zero]
  · have hS : S ≠ 0 := by
      intro hs
      have hh := hcover z hF
      change 1 ≤ S.re at hh
      rw [hs, Complex.zero_re] at hh
      norm_num at hh
    field_simp

lemma exists_formLift_of_periodic_denominator {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {a A : ℝ} (ha : 0 < a)
    (hcut : ∀ y, χ y ≠ 0 → a ≤ y ∧ y ≤ A)
    (hcover : ∀ z, F.val z ≠ 0 → 1 ≤ (series N 0 (fun y => (χ y : ℂ)) z).re) :
    ∃ (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
      (v : SurfaceFormDomain hN), (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N F ∧
      FormJet.completionJet hN v = FormJet.jet F hE ∧
      ‖v‖ ^ 2 = ‖smoothL2Embedding N F‖ ^ 2 +
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  let G := normalizedSeed F χ
  have hG := normalizedSeed_coordinateSmooth hN F hχ ha hcut hcover
  have hGc := normalizedSeed_heightSupport F hcut
  let PF := PeriodizationEnergy.smoothPeriodization hN hG (normalizedSeed_periodic F χ) ha hGc
  have he : PF = F := by
    apply Subtype.ext
    exact periodization_normalizedSeed hN F ha hcut hcover
  have hE := PeriodizationEnergy.smoothPeriodization_finite_energy hN hG (normalizedSeed_periodic F χ) ha hGc
  obtain ⟨v, hv, hj, hn⟩ := PeriodizationEnergy.smoothPeriodization_mem_formDomain hN hG ha hGc (normalizedSeed_periodic F χ)
  change IntegrableOn (PeriodizationEnergy.energy PF.val) (congruenceDomain N) at hE
  change (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N PF at hv
  change FormJet.completionJet hN v = FormJet.jet PF hE at hj
  change ‖v‖ ^ 2 = ‖smoothL2Embedding N PF‖ ^ 2 + ∫ z in congruenceDomain N, PeriodizationEnergy.energy PF.val z at hn
  have hEF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) := by
    simpa only [he] using! hE
  refine ⟨hEF, v, ?_, ?_, ?_⟩
  · simpa only [he] using! hv
  · exact hj.trans (FormJet.jet_congr he hE hEF)
  · simpa only [he] using! hn

end

end Erdos287.MaassPoincare.CuspTransport
end
end

-- Source: Erdos287/SpectralGap/HighStripCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

theorem weighted_highStrip_integral {F : UpperHalfPlane → ℂ} {w : ℝ → ℝ}
    {b : ℝ} (hb : 0 < b)
    (hI : IntegrableOn (fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2) (highStrip b)) :
    IntegrableOn (fun y => w y * horizontalMass F y) (Ici b) ∧
      (∫ y in Ici b, w y * horizontalMass F y) =
        ∫ z in highStrip b, z.im ^ 2 * w z.im * ‖F z‖ ^ 2 := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let A : UpperHalfPlane → ℝ := fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2
  let f := H.indicator A
  let g := (Ici b).indicator (fun y => w y * horizontalMass F y)
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hf : IntegrableOn f standardStrip := by
    change Integrable (H.indicator A) (volume.restrict standardStrip)
    rw [integrable_indicator_iff hH, IntegrableOn, Measure.restrict_restrict hH, inter_comm]
    exact hI
  have hfc : IntegrableOn (fun z => (f z : ℂ)) standardStrip := Complex.ofRealCLM.integrable_comp hf
  have hcoord := integrable_coordinateAreaIntegrand hfc
  have hinner (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (∫ x in Ico (0 : ℝ) 1, coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)) = (g y : ℂ) := by
    have heval (x : ℝ) : coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y) =
        ((if b ≤ y then w y * ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 else 0 : ℝ) : ℂ) := by
      have him : (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im = y := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
        rfl
      change (1 / y ^ 2 : ℝ) • (f (UpperHalfPlane.ofComplex ⟨x, y⟩) : ℂ) = _
      simp only [f, H, Set.indicator, Set.mem_setOf_eq, him]
      split_ifs with hby
      · dsimp only [A]
        rw [him]
        simp only [Complex.real_smul, ← Complex.ofReal_mul]
        congr 1
        field_simp [ne_of_gt (show 0 < y from hy)]
      · simp only [Complex.ofReal_zero, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => heval x), integral_complex_ofReal]
    change _ = ((if b ≤ y then w y * horizontalMass F y else 0 : ℝ) : ℂ)
    split_ifs
    · rw [integral_const_mul]
      rfl
    · simp only [integral_zero, Complex.ofReal_zero]
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hcoord.integral_prod_right.re _ measurableSet_Ioi
    intro y hy
    change (∫ x in Ico (0 : ℝ) 1,
      coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)).re = g y
    rw [hinner y hy, Complex.ofReal_re]
  have hsub : Ici b ⊆ Ioi (0 : ℝ) := fun y hy => hb.trans_le hy
  have htail : IntegrableOn (fun y => w y * horizontalMass F y) (Ici b) := by
    change Integrable ((Ici b).indicator (fun y => w y * horizontalMass F y))
      (volume.restrict (Ioi (0 : ℝ))) at hg
    rwa [integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici, inter_eq_self_of_subset_left hsub] at hg
  refine ⟨htail, ?_⟩
  have hgi : (∫ y in Ioi (0 : ℝ), g y) = ∫ y in Ici b, w y * horizontalMass F y := by
    change (∫ y in Ioi (0 : ℝ), (Ici b).indicator (fun y => w y * horizontalMass F y) y) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left hsub]
  have hfi : (∫ z in standardStrip, f z) = ∫ z in highStrip b, A z := by
    change (∫ z in standardStrip, H.indicator A z) = _
    rw [integral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  rw [← hgi, ← hfi]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact (setIntegral_congr_fun measurableSet_Ioi hinner).symm.trans
    (integral_standardStrip_eq_iterated hfc).symm

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/PeriodicCuspTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspPacking.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

theorem invariant_lintegral_highStrip_le {N : ℕ} (hN : 0 < N)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, F z) ≤ ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
      ∫⁻ z in congruenceDomain N, F z := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let f : UpperHalfPlane → ℝ≥0∞ := H.indicator F
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hf : Measurable f := hF.indicator hH
  have hper : ∀ (g : effectiveInfinity N) z, f (g • z) = f z := by
    intro g z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation g
    have hh : (g • z).im = z.im := by rw [hk, UpperHalfPlane.vadd_im]
    have hvalue : F (g • z) = F z := hinv g.val z
    change (if b ≤ (g • z).im then F (g • z) else 0) = if b ≤ z.im then F z else 0
    rw [hh, hvalue]
  have hpoint (z : UpperHalfPlane) :
      (∑' q : CuspCoset N, f (cuspRepresentative q • z)) ≤
        ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * F z := by
    classical
    let Q := (finite_height_ge hN z hb).toFinset
    have heq : (∑' q : CuspCoset N, f (cuspRepresentative q • z)) = ∑ _q ∈ Q, F z := by
      rw [tsum_eq_sum (s := Q)]
      · apply Finset.sum_congr rfl
        intro q hq
        have hheight : b ≤ (cuspRepresentative q • z).im := by
          rw [PoincareBound.representative_height]
          exact (finite_height_ge hN z hb).mem_toFinset.mp hq
        change H.indicator F (cuspRepresentative q • z) = F z
        rw [Set.indicator_of_mem (show cuspRepresentative q • z ∈ H from hheight), hinv]
      · intro q hq
        apply Set.indicator_of_notMem
        intro hh
        apply hq
        apply (finite_height_ge hN z hb).mem_toFinset.mpr
        change b ≤ height q z
        rwa [← PoincareBound.representative_height]
    have hcard : (Q.card : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
      simpa only [Q, ← Set.ncard_eq_toFinset_card _ (finite_height_ge hN z hb)] using
        ncard_height_ge_le hN z hb
    rw [heq, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul' _ le_rfl
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have hs := PoincareBound.lintegral_periodization f hf hper
  have hleft : (∫⁻ z in standardStrip, f z) = ∫⁻ z in highStrip b, F z := by
    change (∫⁻ z in standardStrip, H.indicator F z) = _
    rw [lintegral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  rw [← hleft, ← hs]
  exact (lintegral_mono hpoint).trans_eq
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)

theorem energy_lintegral_highStrip_le {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, ENNReal.ofReal (PeriodizationEnergy.energy F.val z)) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in congruenceDomain N, ENNReal.ofReal (PeriodizationEnergy.energy F.val z) := by
  apply invariant_lintegral_highStrip_le hN _
    (PeriodizationEnergy.energy_continuous F.property.2.1).measurable.ennreal_ofReal _ hb
  intro g z
  exact congrArg (fun c : ℂ => ENNReal.ofReal c.re) (dirichletDensity_smooth_invariant F F g z)

theorem energy_integrable_highStrip {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {b : ℝ} (hb : 0 < b) :
    IntegrableOn (PeriodizationEnergy.energy F.val) (highStrip b) := by
  refine ⟨(PeriodizationEnergy.energy_continuous F.property.2.1).measurable.aestronglyMeasurable, ?_⟩
  have hsource : (∫⁻ z in congruenceDomain N,
      ENNReal.ofReal (PeriodizationEnergy.energy F.val z)) < ⊤ := by
    have hi := hE.2
    change (∫⁻ z in congruenceDomain N, ‖PeriodizationEnergy.energy F.val z‖ₑ) < ⊤ at hi
    simpa only [Real.enorm_eq_ofReal (PeriodizationEnergy.energy_nonneg _ _)] using hi
  have hbound := (energy_lintegral_highStrip_le hN F hb).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hsource)
  change (∫⁻ z in highStrip b, ‖PeriodizationEnergy.energy F.val z‖ₑ) < ⊤
  simpa only [Real.enorm_eq_ofReal (PeriodizationEnergy.energy_nonneg _ _)] using hbound

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspPackingReal.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

theorem invariant_integrable_highStrip_and_integral_le {N : ℕ} (hN : 0 < N)
    (F : UpperHalfPlane → ℝ) (hF : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hinv : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    (hI : IntegrableOn F (congruenceDomain N)) {b : ℝ} (hb : 0 < b) :
    IntegrableOn F (highStrip b) ∧
      (∫ z in highStrip b, F z) ≤
        (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in congruenceDomain N, F z := by
  have hsource : (∫⁻ z in congruenceDomain N, ENNReal.ofReal (F z)) < ⊤ := by
    have hi := hI.2
    change (∫⁻ z in congruenceDomain N, ‖F z‖ₑ) < ⊤ at hi
    simpa only [Real.enorm_eq_ofReal (hn _)] using hi
  have hbound := invariant_lintegral_highStrip_le hN (fun z => ENNReal.ofReal (F z))
    hF.ennreal_ofReal (fun g z => congrArg ENNReal.ofReal (hinv g z)) hb
  have htarget : IntegrableOn F (highStrip b) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in highStrip b, ‖F z‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (hn _)] using
      hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hsource)
  refine ⟨htarget, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal htarget (Filter.Eventually.of_forall hn),
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hn),
    ← ENNReal.ofReal_mul (show 0 ≤ 1 + Real.pi / ((N : ℝ) * b) by positivity)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (integral_nonneg hn))).mp hbound

theorem smooth_energy_highStrip_bound {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {b : ℝ} (hb : 0 < b) :
    (∫ z in highStrip b, PeriodizationEnergy.energy F.val z) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  exact (invariant_integrable_highStrip_and_integral_le hN _
    (PeriodizationEnergy.energy_continuous F.property.2.1).measurable
    (PeriodizationEnergy.energy_nonneg _)
    (fun g z => congrArg Complex.re (dirichletDensity_smooth_invariant F F g z)) hE hb).2

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/AllCuspPacking.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

lemma effectiveGamma0_one : effectiveGamma0 1 = ⊤ := by
  apply top_unique
  intro g hg
  obtain ⟨a, rfl⟩ := effectiveProjection_surjective g
  refine ⟨a, ?_, rfl⟩
  change (a 1 0 : ZMod 1) = 0
  exact Subsingleton.elim _ _

lemma congruenceCoset_one_subsingleton : Subsingleton (CongruenceCoset 1) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
      apply Quotient.sound
      change (QuotientGroup.rightRel (effectiveGamma0 1)) x y
      apply QuotientGroup.rightRel_apply.mpr
      rw [effectiveGamma0_one]
      trivial

lemma congruenceTrace_one {F : UpperHalfPlane → ℝ≥0∞}
    (hinv : ∀ (g : effectiveModular) z, F (g • z) = F z) (z : UpperHalfPlane) :
    congruenceTrace 1 F z = F z := by
  letI := congruenceCoset_one_subsingleton
  let q : CongruenceCoset 1 := congruenceClass 1
  unfold congruenceTrace
  rw [tsum_eq_single q (fun r hr => False.elim (hr (Subsingleton.elim r q)))]
  exact hinv q.out z

lemma invariant_lintegral_level_one_domain {F : UpperHalfPlane → ℝ≥0∞} (hF : Measurable F)
    (hinv : ∀ (g : effectiveModular) z, F (g • z) = F z) :
    (∫⁻ z in congruenceDomain 1, F z) = ∫⁻ z in ModularGroup.fdo, F z := by
  rw [← lintegral_congruenceTrace F hF]
  apply lintegral_congr
  exact congruenceTrace_one hinv

lemma invariant_value_le_congruenceTrace {N : ℕ} (F : UpperHalfPlane → ℝ≥0∞)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (g : effectiveModular) (z : UpperHalfPlane) : F (g • z) ≤ congruenceTrace N F z := by
  let q : CongruenceCoset N := congruenceClass g
  have he : F (g • z) = F (q.out • z) :=
    invariant_value_of_congruenceClass_eq hinv (Quotient.out_eq q).symm z
  rw [he]
  change F (q.out • z) ≤ ∑' q : CongruenceCoset N, F (q.out • z)
  exact ENNReal.le_tsum (f := fun r : CongruenceCoset N => F (r.out • z)) q

theorem modular_chart_lintegral_highStrip_le {N : ℕ}
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (g : effectiveModular) {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, F (g • z)) ≤ ENNReal.ofReal (1 + Real.pi / b) *
      ∫⁻ z in congruenceDomain N, F z := by
  have htrace := congruenceTrace_measurable (N := N) hF
  have hfull := congruenceTrace_invariant F hinv
  calc
    _ ≤ ∫⁻ z in highStrip b, congruenceTrace N F z :=
      lintegral_mono (fun z => invariant_value_le_congruenceTrace F hinv g z)
    _ ≤ ENNReal.ofReal (1 + Real.pi / b) * ∫⁻ z in congruenceDomain 1, congruenceTrace N F z := by
      simpa only [Nat.cast_one, one_mul] using invariant_lintegral_highStrip_le (N := 1) (by norm_num)
        (congruenceTrace N F) htrace (fun h z => hfull h.val z) hb
    _ = ENNReal.ofReal (1 + Real.pi / b) * ∫⁻ z in ModularGroup.fdo, congruenceTrace N F z :=
      congrArg (ENNReal.ofReal (1 + Real.pi / b) * ·) (invariant_lintegral_level_one_domain htrace hfull)
    _ = _ := by rw [lintegral_congruenceTrace F hF]

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspCharts.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section

lemma conjugate_level_translation_mem_Gamma0 (N : ℕ) (g : SL(2, ℤ)) (k : ℤ) :
    g * ModularGroup.T ^ ((N : ℤ) * k) * g⁻¹ ∈ CongruenceSubgroup.Gamma0 N := by
  have ht : ModularGroup.T ^ ((N : ℤ) * k) ∈ CongruenceSubgroup.Gamma N := by
    simpa only [Int.natAbs_natCast] using
      CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (N : ℤ) ((N : ℤ) * k) (dvd_mul_right _ _)
  have hc := (CongruenceSubgroup.Gamma_normal N).conj_mem _ ht g
  exact (CongruenceSubgroup.Gamma0_mem).mpr ((CongruenceSubgroup.Gamma_mem.mp hc).2.2.1)

theorem modular_cusp_period (N : ℕ) (F : smoothL2Domain N) (g : SL(2, ℤ)) (k : ℤ)
    (z : UpperHalfPlane) :
    F.val (g • ((((N : ℤ) * k : ℤ) : ℝ) +ᵥ z)) = F.val (g • z) := by
  have hh := invariant_gamma_of_effective F.property.1
    ⟨g * ModularGroup.T ^ ((N : ℤ) * k) * g⁻¹, conjugate_level_translation_mem_Gamma0 N g k⟩ (g • z)
  simpa only [mul_smul, inv_smul_smul, UpperHalfPlane.modular_T_zpow_smul] using hh

def widthDilation {N : ℕ} (hN : 0 < N) : SL(2, ℝ) :=
  ⟨!![Real.sqrt (N : ℝ), 0; 0, (Real.sqrt (N : ℝ))⁻¹], by
    have hs : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN)
    simp [Matrix.det_fin_two_of, hs]⟩

lemma coe_widthDilation_smul {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    ((widthDilation hN • z : UpperHalfPlane) : ℂ) = (N : ℂ) * z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change (((Real.sqrt (N : ℝ) : ℂ) * z + 0) /
    (0 * z + ((Real.sqrt (N : ℝ))⁻¹ : ℝ))) = (N : ℂ) * z
  simp only [mul_zero, zero_mul, zero_add, add_zero, Complex.ofReal_inv, div_inv_eq_mul]
  have hs : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_cast
  calc
    _ = (Real.sqrt (N : ℝ) : ℂ) ^ 2 * z := by ring
    _ = _ := by rw [hs]

lemma widthDilation_translate {N : ℕ} (hN : 0 < N) (k : ℤ) (z : UpperHalfPlane) :
    widthDilation hN • ((k : ℝ) +ᵥ z) =
      (((N : ℤ) * k : ℤ) : ℝ) +ᵥ (widthDilation hN • z) := by
  apply UpperHalfPlane.ext
  simp only [coe_widthDilation_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_natCast]
  push_cast
  ring

def modularCuspChart {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ)) :
    UpperHalfPlane → ℂ := fun z => F.val (g • (widthDilation hN • z))

lemma modularCuspChart_periodic {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ))
    (k : ℤ) (z : UpperHalfPlane) :
    modularCuspChart hN F g ((k : ℝ) +ᵥ z) = modularCuspChart hN F g z := by
  unfold modularCuspChart
  rw [widthDilation_translate]
  exact modular_cusp_period N F g k _

lemma modularCuspChart_coordinateSmooth {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) (g : SL(2, ℤ)) :
    CoordinateSmooth (modularCuspChart hN F g) :=
  coordinateSmooth_realMobius (F.property.2.1.mobius g) (widthDilation hN)

lemma widthDilation_measurePreserving {N : ℕ} (hN : 0 < N) :
    MeasurePreserving (widthDilation hN • · : UpperHalfPlane → UpperHalfPlane) volume volume := by
  change MeasurePreserving (Matrix.SpecialLinearGroup.mapGL ℝ (widthDilation hN) • · :
    UpperHalfPlane → UpperHalfPlane) volume volume
  exact measurePreserving_smul _ _

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/NormalizedCuspPacking.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise MatrixGroups ENNReal

noncomputable section

lemma widthDilation_re {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    (widthDilation hN • z).re = (N : ℝ) * z.re := by
  have hh := congrArg Complex.re (coe_widthDilation_smul hN z)
  simpa only [UpperHalfPlane.coe_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using hh

lemma widthDilation_im {N : ℕ} (hN : 0 < N) (z : UpperHalfPlane) :
    (widthDilation hN • z).im = (N : ℝ) * z.im := by
  have hh := congrArg Complex.im (coe_widthDilation_smul hN z)
  simpa only [UpperHalfPlane.coe_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero] using hh

def stripShift (j : ℕ) : effectiveModular := effectiveProjection (ModularGroup.T ^ (j : ℤ))

lemma widthDilation_highStrip_subset {N : ℕ} (hN : 0 < N) (b : ℝ) :
    widthDilation hN • highStrip b ⊆
      ⋃ j : Fin N, stripShift j • highStrip ((N : ℝ) * b) := by
  rintro _ ⟨z, hz, rfl⟩
  let w := widthDilation hN • z
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hw0 : 0 ≤ w.re := by dsimp only [w]; rw [widthDilation_re]; exact mul_nonneg hNR.le hz.1.1
  have hwN : w.re < N := by
    dsimp only [w]
    rw [widthDilation_re]
    nlinarith [hz.1.2]
  let j := Nat.floor w.re
  have hjN : j < N := (Nat.floor_lt hw0).mpr hwN
  have hjle : (j : ℝ) ≤ w.re := Nat.floor_le hw0
  have hjlt : w.re < (j : ℝ) + 1 := Nat.lt_floor_add_one w.re
  let v := (-(j : ℝ)) +ᵥ w
  have hv : v ∈ highStrip ((N : ℝ) * b) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change 0 ≤ (-(j : ℝ)) + w.re
      linarith
    · change (-(j : ℝ)) + w.re < 1
      linarith
    · change (N : ℝ) * b ≤ v.im
      rw [UpperHalfPlane.vadd_im]
      dsimp only [w]
      rw [widthDilation_im]
      exact mul_le_mul_of_nonneg_left hz.2 hNR.le
  refine mem_iUnion.mpr ⟨⟨j, hjN⟩, v, hv, ?_⟩
  change stripShift j • v = w
  rw [stripShift, effectiveProjection_smul, UpperHalfPlane.modular_T_zpow_smul]
  apply UpperHalfPlane.ext
  simp only [v, UpperHalfPlane.coe_vadd, Complex.ofReal_neg, Complex.ofReal_intCast,
    Int.cast_natCast]
  push_cast
  ring

theorem normalized_modular_chart_lintegral_highStrip_le {N : ℕ} (hN : 0 < N)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (g : effectiveModular) {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, F (g • (widthDilation hN • z))) ≤
      (N : ℝ≥0∞) * (ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in congruenceDomain N, F z) := by
  have hNb : 0 < (N : ℝ) * b := mul_pos (by exact_mod_cast hN) hb
  calc
    _ = ∫⁻ z in widthDilation hN • highStrip b, F (g • z) := by
      have hh := (widthDilation_measurePreserving hN).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (fun z => F (g • z)) (highStrip b)
      rwa [Set.image_smul] at hh
    _ ≤ ∫⁻ z in ⋃ j : Fin N, stripShift j • highStrip ((N : ℝ) * b), F (g • z) :=
      lintegral_mono_set (widthDilation_highStrip_subset hN b)
    _ ≤ ∑' j : Fin N, ∫⁻ z in stripShift j • highStrip ((N : ℝ) * b), F (g • z) :=
      lintegral_iUnion_le _ _
    _ = ∑' j : Fin N, ∫⁻ z in highStrip ((N : ℝ) * b), F ((g * stripShift j) • z) := by
      apply tsum_congr
      intro j
      have hh := (effective_measurePreserving (stripShift j)).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (fun z => F (g • z)) (highStrip ((N : ℝ) * b))
      rw [Set.image_smul] at hh
      simpa only [mul_smul] using hh.symm
    _ ≤ ∑' _j : Fin N, ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in congruenceDomain N, F z := ENNReal.tsum_le_tsum
      (fun j => modular_chart_lintegral_highStrip_le F hF hinv (g * stripShift j) hNb)
    _ = _ := by rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/HighStripProduct.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

lemma coe_highStrip {b : ℝ} (hb : 0 < b) :
    ((↑) : UpperHalfPlane → ℂ) '' highStrip b =
      Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ici b) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hw
    exact ⟨⟨w, hb.trans_le hw.2⟩, hw, rfl⟩

lemma integrable_highStrip_iff_coordinate {b : ℝ} (hb : 0 < b)
    (f : UpperHalfPlane → ℂ) :
    IntegrableOn f (highStrip b) ↔ Integrable (coordinateAreaIntegrand f)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ici b))) := by
  rw [integrableOn_hyperbolic_iff_complex f _ (measurableSet_highStrip b), coe_highStrip hb]
  have he : coordinateAreaIntegrand f ∘ Complex.measurableEquivRealProd =
      complexAreaIntegrand f := by
    funext w
    simp only [coordinateAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he]
  have hh := Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding
      (s := Ico (0 : ℝ) 1 ×ˢ Ici b) (f := coordinateAreaIntegrand f)
  simpa only [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hh

theorem integral_highStrip_eq_iterated {b : ℝ} (hb : 0 < b)
    {f : UpperHalfPlane → ℂ} (hf : IntegrableOn f (highStrip b)) :
    (∫ z in highStrip b, f z) = ∫ y in Ici b, ∫ x in Ico (0 : ℝ) 1,
      (1 / y ^ 2 : ℝ) • f (UpperHalfPlane.ofComplex ⟨x, y⟩) := by
  rw [integral_hyperbolic_eq_complex f _ (measurableSet_highStrip b), coe_highStrip hb]
  have he : coordinateAreaIntegrand f ∘ Complex.measurableEquivRealProd =
      complexAreaIntegrand f := by
    funext w
    simp only [coordinateAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he]
  simp only [Function.comp_apply]
  rw [Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  change (∫ p : ℝ × ℝ, coordinateAreaIntegrand f p
    ∂volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ici b)) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ ((integrable_highStrip_iff_coordinate hb f).mp hf)]
  rfl

lemma heightLift_integrable_sq {b : ℝ} (hb : 0 < b) {φ : ℝ → ℂ}
    (hI : IntegrableOn (fun y => (1 / y ^ 2) * ‖φ y‖ ^ 2) (Ici b)) :
    IntegrableOn (fun z : UpperHalfPlane => ‖φ z.im‖ ^ 2) (highStrip b) := by
  have hIc := Complex.ofRealCLM.integrable_comp hI
  have hp := hIc.comp_snd (volume.restrict (Ico (0 : ℝ) 1))
  have hc : IntegrableOn (fun z : UpperHalfPlane => (‖φ z.im‖ ^ 2 : ℂ)) (highStrip b) := by
    apply (integrable_highStrip_iff_coordinate hb _).mpr
    apply hp.congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici)] with p hp
    have hy := hb.trans_le hp
    have him : (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ)).im = p.2 := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨p.1, p.2⟩ : ℂ)) hy]
      rfl
    change (((1 / p.2 ^ 2) * ‖φ p.2‖ ^ 2 : ℝ) : ℂ) =
      (1 / p.2 ^ 2 : ℝ) • (‖φ (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ)).im‖ ^ 2 : ℂ)
    rw [him, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  convert hc.re using 1
  funext z
  change ‖φ z.im‖ ^ 2 = ((‖φ z.im‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/BoxCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

def cuspBox (b B : ℝ) : Set UpperHalfPlane := highStrip b ∩ {z | z.im ≤ B}

lemma measurableSet_cuspBox (b B : ℝ) : MeasurableSet (cuspBox b B) :=
  (measurableSet_highStrip b).inter (isClosed_le UpperHalfPlane.continuous_im continuous_const).measurableSet

lemma cuspBox_subset_heightBox (b B : ℝ) : cuspBox b B ⊆ heightBox b B := by
  rintro z ⟨⟨hzx, hzb⟩, hzB⟩
  exact ⟨⟨hzx.1, hzx.2.le⟩, hzb, hzB⟩

theorem weighted_box_integral {F : UpperHalfPlane → ℂ} {w : ℝ → ℝ}
    {b B : ℝ} (hb : 0 < b)
    (hI : IntegrableOn (fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2) (cuspBox b B)) :
    IntegrableOn (fun y => w y * horizontalMass F y) (Icc b B) ∧
      (∫ y in Icc b B, w y * horizontalMass F y) =
        ∫ z in cuspBox b B, z.im ^ 2 * w z.im * ‖F z‖ ^ 2 := by
  let H : Set UpperHalfPlane := {z | z.im ≤ B}
  let G := H.indicator F
  let A : UpperHalfPlane → ℝ := fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2
  have hH : MeasurableSet H := (isClosed_le UpperHalfPlane.continuous_im continuous_const).measurableSet
  have hGa (z : UpperHalfPlane) : z.im ^ 2 * w z.im * ‖G z‖ ^ 2 = H.indicator A z := by
    by_cases hz : z ∈ H <;> simp [G, Set.indicator, hz, A]
  have hG : IntegrableOn (fun z => z.im ^ 2 * w z.im * ‖G z‖ ^ 2) (highStrip b) := by
    simp_rw [hGa]
    change Integrable (H.indicator A) (volume.restrict (highStrip b))
    rw [integrable_indicator_iff hH, IntegrableOn, Measure.restrict_restrict hH, inter_comm]
    exact hI
  have hleft (y : ℝ) (hy : 0 < y) : w y * horizontalMass G y =
      (Iic B).indicator (fun y => w y * horizontalMass F y) y := by
    have hm : horizontalMass G y = if y ≤ B then horizontalMass F y else 0 := by
      have hp (x : ℝ) : ‖G (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 =
          if y ≤ B then ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 else 0 := by
        have him : (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im = y := by
          rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
          rfl
        simp only [G, H, Set.indicator, Set.mem_setOf_eq, him]
        split_ifs <;> simp
      unfold horizontalMass
      simp_rw [hp]
      split_ifs <;> simp only [integral_zero]
    rw [hm]
    by_cases hyB : y ≤ B <;> simp [Set.indicator, hyB]
  have hAE : (fun y => w y * horizontalMass G y) =ᵐ[volume.restrict (Ici b)]
      (Iic B).indicator (fun y => w y * horizontalMass F y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    exact hleft y (hb.trans_le hy)
  have hset : Iic B ∩ Ici b = Icc b B := by ext y; simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_Icc]; tauto
  obtain ⟨hGi, hGe⟩ := weighted_highStrip_integral (F := G) (w := w) hb hG
  have htarget := hGi.congr hAE
  rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic, hset] at htarget
  refine ⟨htarget, ?_⟩
  have hLi : (∫ y in Ici b, w y * horizontalMass G y) = ∫ y in Icc b B, w y * horizontalMass F y := by
    rw [integral_congr_ae hAE, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hset]
  have hRi : (∫ z in highStrip b, z.im ^ 2 * w z.im * ‖G z‖ ^ 2) =
      ∫ z in cuspBox b B, z.im ^ 2 * w z.im * ‖F z‖ ^ 2 := by
    simp_rw [hGa]
    rw [integral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  exact hLi.symm.trans (hGe.trans hRi)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/BoxL2.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/DomainApproximation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section

lemma domainMeasure_isFinite {N : ℕ} (hN : 0 < N) :
    IsFiniteMeasure (volume.restrict (congruenceDomain N)) := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact ⟨by simpa only [Measure.restrict_apply_univ] using HolomorphicSieve.volume_congruenceDomain_lt_top N⟩

def domainValue {N : ℕ} (F : smoothL2Domain N) : Lp ℂ 2 (volume.restrict (congruenceDomain N)) :=
  F.property.2.2.toLp F.val

def domainCoreApproximation {N : ℕ} (hN : 0 < N) (K : Set UpperHalfPlane) (hK : MeasurableSet K) :
    BoundedContinuousFunction UpperHalfPlane ℂ →L[ℂ] Lp ℂ 2 (volume.restrict (congruenceDomain N)) := by
  letI := domainMeasure_isFinite hN
  let c := indicatorConstLp (μ := volume.restrict (congruenceDomain N)) ∞ hK (measure_ne_top _ _) (1 : ℂ)
  exact ((ContinuousLinearMap.mul ℂ ℂ).holderL (volume.restrict (congruenceDomain N)) ∞ 2 2 c).comp
    (BoundedContinuousFunction.toLp 2 (volume.restrict (congruenceDomain N)) ℂ)

lemma domainCoreApproximation_coe {N : ℕ} (hN : 0 < N) (K : Set UpperHalfPlane) (hK : MeasurableSet K)
    (g : BoundedContinuousFunction UpperHalfPlane ℂ) :
    domainCoreApproximation hN K hK g =ᵐ[volume.restrict (congruenceDomain N)] K.indicator g := by
  letI := domainMeasure_isFinite hN
  let c := indicatorConstLp (μ := volume.restrict (congruenceDomain N)) ∞ hK (measure_ne_top _ _) (1 : ℂ)
  have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) c
    (BoundedContinuousFunction.toLp 2 (volume.restrict (congruenceDomain N)) ℂ g)
  filter_upwards [hh, indicatorConstLp_coeFn (p := ∞) (hs := hK)
    (hμs := measure_ne_top (volume.restrict (congruenceDomain N)) K) (c := (1 : ℂ)),
    BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (congruenceDomain N)) ℂ g] with z hz hc hg
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 2 c
    (BoundedContinuousFunction.toLp 2 (volume.restrict (congruenceDomain N)) ℂ g)) z = _
  rw [hz, hc, hg, ContinuousLinearMap.mul_apply']
  by_cases h : z ∈ K <;> simp [Set.indicator, h]

theorem domainCoreApproximation_error_le {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {K : Set UpperHalfPlane} (hK : IsCompact K) (g : BoundedContinuousFunction UpperHalfPlane ℂ) :
    ‖domainValue F - domainCoreApproximation hN K hK.measurableSet g‖ ^ 2 ≤
      (∫ z in K, ‖F.val z - g z‖ ^ 2) + ∫ z in congruenceDomain N \ K, ‖F.val z‖ ^ 2 := by
  classical
  let u := domainValue F - domainCoreApproximation hN K hK.measurableSet g
  have huc : u =ᵐ[volume.restrict (congruenceDomain N)]
      fun z => if z ∈ K then F.val z - g z else F.val z := by
    filter_upwards [Lp.coeFn_sub (domainValue F) (domainCoreApproximation hN K hK.measurableSet g),
      F.property.2.2.coeFn_toLp, domainCoreApproximation_coe hN K hK.measurableSet g] with z hz hF hg
    change domainValue F z = F.val z at hF
    rw [hz, Pi.sub_apply, hF, hg]
    by_cases hk : z ∈ K <;> simp [Set.indicator, hk]
  have hi : Integrable (fun z => ‖u z‖ ^ 2) (volume.restrict (congruenceDomain N)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have hleft : (∫ z in K, ‖u z‖ ^ 2 ∂volume.restrict (congruenceDomain N)) =
      ∫ z in K ∩ congruenceDomain N, ‖F.val z - g z‖ ^ 2 := by
    have he : (∫ z in K, ‖u z‖ ^ 2 ∂volume.restrict (congruenceDomain N)) =
        ∫ z in K, ‖F.val z - g z‖ ^ 2 ∂volume.restrict (congruenceDomain N) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae huc, ae_restrict_mem hK.measurableSet] with z hz hk
      rw [hz, if_pos hk]
    rw [he, Measure.restrict_restrict hK.measurableSet]
  have hright : (∫ z in Kᶜ, ‖u z‖ ^ 2 ∂volume.restrict (congruenceDomain N)) =
      ∫ z in congruenceDomain N \ K, ‖F.val z‖ ^ 2 := by
    have he : (∫ z in Kᶜ, ‖u z‖ ^ 2 ∂volume.restrict (congruenceDomain N)) =
        ∫ z in Kᶜ, ‖F.val z‖ ^ 2 ∂volume.restrict (congruenceDomain N) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae huc, ae_restrict_mem hK.measurableSet.compl] with z hz hk
      rw [hz, if_neg hk]
    have hs : Kᶜ ∩ congruenceDomain N = congruenceDomain N \ K := by
      ext z
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
    rw [he, Measure.restrict_restrict hK.measurableSet.compl, hs]
  rw [PoincareBound.l2_norm_sq_eq_integral, ← integral_add_compl hK.measurableSet hi, hleft, hright]
  apply add_le_add _ le_rfl
  exact setIntegral_mono_set
    (((F.property.2.1.continuous.sub g.continuous).norm.pow 2).continuousOn.integrableOn_compact hK)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun z (hz : z ∈ K ∩ congruenceDomain N) => hz.1))

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CompactBoxCover.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise MatrixGroups ENNReal

noncomputable section

def integerShift (j : ℤ) : effectiveModular := effectiveProjection (ModularGroup.T ^ j)

theorem compact_subset_finite_cuspBoxes {K : Set UpperHalfPlane} (hK : IsCompact K) :
    ∃ b B : ℝ, ∃ hb : 0 < b, b < B ∧ ∃ J : Finset ℤ,
      K ⊆ ⋃ j : J, integerShift j • cuspBox b B := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 2, by norm_num, by norm_num, ∅, empty_subset _⟩
  obtain ⟨u, hu, humin⟩ := hK.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨v, hv, hvmax⟩ := hK.exists_isMaxOn hne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨a, ha, hamin⟩ := hK.exists_isMinOn hne UpperHalfPlane.continuous_re.continuousOn
  obtain ⟨A, hA, hAmax⟩ := hK.exists_isMaxOn hne UpperHalfPlane.continuous_re.continuousOn
  let b := u.im / 2
  let B := v.im + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hbB : b < B := by
    have hh := humin hv
    change u.im ≤ v.im at hh
    dsimp only [b, B]
    linarith [u.im_pos]
  let J : Finset ℤ := Finset.Icc (Int.floor a.re) (Int.floor A.re)
  refine ⟨b, B, hb, hbB, J, ?_⟩
  intro z hz
  let j := Int.floor z.re
  have hj : j ∈ J := by
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (hamin hz), Int.floor_mono (hAmax hz)⟩
  let w := (-(j : ℝ)) +ᵥ z
  have hw : w ∈ cuspBox b B := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · change 0 ≤ -(j : ℝ) + z.re
      have hh := Int.floor_le z.re
      dsimp only [j]
      linarith
    · change -(j : ℝ) + z.re < 1
      have hh := Int.lt_floor_add_one z.re
      dsimp only [j]
      linarith
    · change b ≤ w.im
      rw [UpperHalfPlane.vadd_im]
      have hh := humin hz
      change u.im ≤ z.im at hh
      dsimp only [b]
      linarith [u.im_pos]
    · change w.im ≤ B
      rw [UpperHalfPlane.vadd_im]
      have hh := hvmax hz
      change z.im ≤ v.im at hh
      dsimp only [B]
      linarith
  refine mem_iUnion.mpr ⟨⟨j, hj⟩, w, hw, ?_⟩
  change integerShift j • w = z
  rw [integerShift, effectiveProjection_smul, UpperHalfPlane.modular_T_zpow_smul]
  apply UpperHalfPlane.ext
  simp [w, UpperHalfPlane.coe_vadd]

theorem periodic_lintegral_compact_le {F : UpperHalfPlane → ℝ≥0∞}
    (hper : ∀ j : ℤ, ∀ z, F ((j : ℝ) +ᵥ z) = F z)
    {K : Set UpperHalfPlane} {b B : ℝ} (J : Finset ℤ)
    (hcover : K ⊆ ⋃ j : J, integerShift j • cuspBox b B) :
    (∫⁻ z in K, F z) ≤ (J.card : ℝ≥0∞) * ∫⁻ z in cuspBox b B, F z := by
  apply (lintegral_mono_set hcover).trans
  apply (lintegral_iUnion_le _ _).trans
  have he (j : J) : (∫⁻ z in integerShift j • cuspBox b B, F z) = ∫⁻ z in cuspBox b B, F z := by
    have hh := (effective_measurePreserving (integerShift j)).setLIntegral_comp_emb
      (measurableEmbedding_const_smul _) F (cuspBox b B)
    rw [Set.image_smul] at hh
    rw [← hh]
    apply lintegral_congr
    intro z
    rw [integerShift, effectiveProjection_smul, UpperHalfPlane.modular_T_zpow_smul, hper]
  simp_rw [he]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/SurfaceCuspTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

theorem smooth_square_mass_integrable_highStrip {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => ‖F.val z‖ ^ 2) (highStrip b) := by
  exact (invariant_integrable_highStrip_and_integral_le hN _
    (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
    (fun g z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 g z))
    ((memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2) hb).1

lemma smooth_horizontal_periodic {N : ℕ} (F : smoothL2Domain N) (k : ℤ) (z : UpperHalfPlane) :
    F.val ((k : ℝ) +ᵥ z) = F.val z := by
  have hh := invariant_gamma_of_effective F.property.1 (translation N k) z
  change F.val ((ModularGroup.T ^ k) • z) = _ at hh
  rwa [UpperHalfPlane.modular_T_zpow_smul] at hh

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/SurfaceCoefficientBudgets.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity

noncomputable section

lemma smooth_coefficient_sq_le_horizontalMass {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    ‖heightFourierCoefficient F n y‖ ^ 2 ≤ horizontalMass F y := by
  have hs := hasSum_coefficient_sq hF hper hy
  have hh := hs.summable.le_tsum n (fun _ _ => sq_nonneg _)
  simpa only [hs.tsum_eq, coefficient_eq n hy] using hh

lemma heightCoefficient_interval_continuous {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (n : ℤ) {b B : ℝ} (hb : 0 < b) :
    ContinuousOn (heightFourierCoefficient F n) (Icc b B) :=
  (heightFourierCoefficient_contDiffOn hF n).continuousOn.mono
    (fun _ hy => hb.trans_le hy.1)

theorem smooth_fourier_height_mass_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (n : ℤ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) :
    (∫ y in b..B, ‖heightFourierCoefficient F.val n y‖ ^ 2) ≤
      B ^ 2 * (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 := by
  have hmass := smooth_square_mass_integrable_highStrip hN F hb
  have hcancel (z : UpperHalfPlane) : z.im ^ 2 * (1 / z.im ^ 2) * ‖F.val z‖ ^ 2 = ‖F.val z‖ ^ 2 := by
    field_simp [ne_of_gt z.im_pos]
  have hMc : IntegrableOn (fun z => z.im ^ 2 * (1 / z.im ^ 2) * ‖F.val z‖ ^ 2)
      (highStrip b) := by simp_rw [hcancel]; exact hmass
  have hM := weighted_highStrip_integral (F := F.val) (w := fun y => 1 / y ^ 2) hb hMc
  simp_rw [hcancel] at hM
  have hmi := hM.1.mono_set (show Icc b B ⊆ Ici b from fun _ h => h.1)
  have hci : IntegrableOn (fun y => ‖heightFourierCoefficient F.val n y‖ ^ 2) (Icc b B) :=
    ((heightCoefficient_interval_continuous F.property.2.1 n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  have hpoint (y : ℝ) (hy : y ∈ Icc b B) :
      ‖heightFourierCoefficient F.val n y‖ ^ 2 ≤ B ^ 2 * ((1 / y ^ 2) * horizontalMass F.val y) := by
    have hypos := hb.trans_le hy.1
    have hcoef := smooth_coefficient_sq_le_horizontalMass F.property.2.1 (smooth_horizontal_periodic F) n hypos
    have hscale : 1 ≤ B ^ 2 / y ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hypos)).mpr
      nlinarith [hy.2]
    calc
      _ ≤ horizontalMass F.val y := hcoef
      _ ≤ (B ^ 2 / y ^ 2) * horizontalMass F.val y :=
        le_mul_of_one_le_left (horizontalMass_nonneg _ _) hscale
      _ = _ := by ring
  rw [intervalIntegral.integral_of_le hbB, ← integral_Icc_eq_integral_Ioc]
  have hlocal := setIntegral_mono_on hci (hmi.const_mul (B ^ 2)) measurableSet_Icc hpoint
  rw [integral_const_mul] at hlocal
  have hsub : (∫ y in Icc b B, (1 / y ^ 2) * horizontalMass F.val y) ≤
      ∫ y in Ici b, (1 / y ^ 2) * horizontalMass F.val y := setIntegral_mono_set hM.1
    (Filter.Eventually.of_forall (fun y => mul_nonneg (by positivity) (horizontalMass_nonneg _ _)))
    (Filter.Eventually.of_forall (fun y (hy : y ∈ Icc b B) => hy.1))
  have hp := (invariant_integrable_highStrip_and_integral_le hN _
    (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
    (fun g z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 g z))
    ((memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2) hb).2
  calc
    _ ≤ B ^ 2 * ∫ y in Icc b B, (1 / y ^ 2) * horizontalMass F.val y := hlocal
    _ ≤ B ^ 2 * ∫ y in Ici b, (1 / y ^ 2) * horizontalMass F.val y :=
      mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
    _ = B ^ 2 * ∫ z in highStrip b, ‖F.val z‖ ^ 2 := congrArg (B ^ 2 * ·) hM.2
    _ ≤ B ^ 2 * ((1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by ring

theorem smooth_fourier_height_derivative_mass_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (n : ℤ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) :
    (∫ y in b..B, ‖heightFourierCoefficient (verticalDerivative F.val) n y‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  have hEh := energy_integrable_highStrip hN F hE hb
  have hA : IntegrableOn (fun z => z.im ^ 2 * ‖verticalDerivative F.val z‖ ^ 2) (highStrip b) := by
    apply hEh.mono'
      ((UpperHalfPlane.continuous_im.pow 2).mul
        (F.property.2.1.verticalDerivative.continuous.norm.pow 2)).measurable.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  have hAc : IntegrableOn (fun z => z.im ^ 2 * (1 : ℝ) * ‖verticalDerivative F.val z‖ ^ 2)
      (highStrip b) := by simpa only [mul_one] using hA
  have hD := weighted_highStrip_integral (F := verticalDerivative F.val) (w := fun _ => 1) hb hAc
  simp only [one_mul, mul_one] at hD
  have hci : IntegrableOn (fun y => ‖heightFourierCoefficient (verticalDerivative F.val) n y‖ ^ 2)
      (Icc b B) :=
    ((heightCoefficient_interval_continuous F.property.2.1.verticalDerivative n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_of_le hbB, ← integral_Icc_eq_integral_Ioc]
  have hlocal := setIntegral_mono_on hci
    (hD.1.mono_set (show Icc b B ⊆ Ici b from fun _ h => h.1)) measurableSet_Icc
    (fun y hy => smooth_coefficient_sq_le_horizontalMass F.property.2.1.verticalDerivative
      (verticalDerivative_periodic F.property.2.1 (smooth_horizontal_periodic F)) n (hb.trans_le hy.1))
  have hsub : (∫ y in Icc b B, horizontalMass (verticalDerivative F.val) y) ≤
      ∫ y in Ici b, horizontalMass (verticalDerivative F.val) y := setIntegral_mono_set hD.1
    (Filter.Eventually.of_forall (fun y => horizontalMass_nonneg _ y))
    (Filter.Eventually.of_forall (fun y (hy : y ∈ Icc b B) => hy.1))
  have hDE : (∫ y in Ici b, horizontalMass (verticalDerivative F.val) y) ≤
      ∫ z in highStrip b, PeriodizationEnergy.energy F.val z := by
    rw [hD.2]
    apply integral_mono hA hEh
    intro z
    rw [PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  exact hlocal.trans (hsub.trans (hDE.trans (smooth_energy_highStrip_bound hN F hE hb)))

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/TauCetiPort/Smooth/ZeroEigenvalue/HorizontalBudget.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity SpectralGap
open scoped ContDiff

noncomputable section

theorem smooth_fourier_height_horizontal_derivative_mass_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (n : ℤ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) :
    (∫ y in b..B, ‖heightFourierCoefficient (horizontalDerivative F.val) n y‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  have hEh := energy_integrable_highStrip hN F hE hb
  have hA : IntegrableOn (fun z => z.im ^ 2 * ‖horizontalDerivative F.val z‖ ^ 2) (highStrip b) := by
    apply hEh.mono'
      ((UpperHalfPlane.continuous_im.pow 2).mul
        (F.property.2.1.horizontalDerivative.continuous.norm.pow 2)).measurable.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hAc : IntegrableOn (fun z => z.im ^ 2 * (1 : ℝ) * ‖horizontalDerivative F.val z‖ ^ 2)
      (highStrip b) := by simpa only [mul_one] using hA
  have hD := weighted_highStrip_integral (F := horizontalDerivative F.val) (w := fun _ => 1) hb hAc
  simp only [one_mul, mul_one] at hD
  have hci : IntegrableOn (fun y => ‖heightFourierCoefficient (horizontalDerivative F.val) n y‖ ^ 2)
      (Icc b B) :=
    ((heightCoefficient_interval_continuous F.property.2.1.horizontalDerivative n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_of_le hbB, ← integral_Icc_eq_integral_Ioc]
  have hlocal := setIntegral_mono_on hci
    (hD.1.mono_set (show Icc b B ⊆ Ici b from fun _ h => h.1)) measurableSet_Icc
    (fun y hy => smooth_coefficient_sq_le_horizontalMass F.property.2.1.horizontalDerivative
      (horizontalDerivative_periodic F.property.2.1 (smooth_horizontal_periodic F)) n (hb.trans_le hy.1))
  have hsub : (∫ y in Icc b B, horizontalMass (horizontalDerivative F.val) y) ≤
      ∫ y in Ici b, horizontalMass (horizontalDerivative F.val) y := setIntegral_mono_set hD.1
    (Filter.Eventually.of_forall (fun y => horizontalMass_nonneg _ y))
    (Filter.Eventually.of_forall (fun y (hy : y ∈ Icc b B) => hy.1))
  have hDE : (∫ y in Ici b, horizontalMass (horizontalDerivative F.val) y) ≤
      ∫ z in highStrip b, PeriodizationEnergy.energy F.val z := by
    rw [hD.2]
    apply integral_mono hA hEh
    intro z
    rw [PeriodizationEnergy.energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  exact hlocal.trans (hsub.trans (hDE.trans (smooth_energy_highStrip_bound hN F hE hb)))

lemma smooth_nonzero_coefficient_le_horizontal_derivative {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    ‖heightFourierCoefficient F n y‖ ^ 2 ≤
      ‖heightFourierCoefficient (horizontalDerivative F) n y‖ ^ 2 := by
  have he := coefficient_horizontalDerivative hF hper n y
  rw [coefficient_eq n hy, coefficient_eq n hy] at he
  rw [he, norm_mul, mul_pow]
  have hn0 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hn
  have hpi : 1 ≤ (2 : ℝ) * |Real.pi| := by
    rw [abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hfactor : 1 ≤ ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn0)
      (one_le_pow₀ hpi)
  exact le_mul_of_one_le_left (sq_nonneg _) hfactor

theorem smooth_nonzero_fourier_height_energy_bound {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {n : ℤ} (hn : n ≠ 0) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B) :
    (∫ y in Icc b B, ‖heightFourierCoefficient F.val n y‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) *
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  have hci : IntegrableOn (fun y => ‖heightFourierCoefficient F.val n y‖ ^ 2) (Icc b B) :=
    ((heightCoefficient_interval_continuous F.property.2.1 n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  have hdi : IntegrableOn (fun y => ‖heightFourierCoefficient (horizontalDerivative F.val) n y‖ ^ 2) (Icc b B) :=
    ((heightCoefficient_interval_continuous F.property.2.1.horizontalDerivative n hb).norm.pow 2).integrableOn_compact isCompact_Icc
  have hlocal := setIntegral_mono_on hci hdi measurableSet_Icc
    (fun y hy => smooth_nonzero_coefficient_le_horizontal_derivative F.property.2.1
      (smooth_horizontal_periodic F) hn (hb.trans_le hy.1))
  have hd := smooth_fourier_height_horizontal_derivative_mass_bound hN F hE n hb hbB
  rw [intervalIntegral.integral_of_le hbB, ← integral_Icc_eq_integral_Ioc] at hd
  exact hlocal.trans hd

end

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/SpectralGap/CompactOrbitSeeds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section


lemma compact_orbit_terms_hasFiniteSupport {N : ℕ} (hN : 0 < N)
    {F : UpperHalfPlane → ℂ} {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (z : UpperHalfPlane) :
    (fun p : CuspCoset N × ℤ => F (parabolicProduct N p • z)).HasFiniteSupport := by
  apply Set.Finite.of_finite_fibers Prod.fst
  · apply (finite_height_ge hN z hb).subset
    rintro q ⟨⟨q', k⟩, hp, rfl⟩
    change F (parabolicProduct N (q', k) • z) ≠ 0 at hp
    rw [parabolicProduct_smul] at hp
    have hh := (hcut _ hp).1
    rw [UpperHalfPlane.vadd_im, PoincareBound.representative_height] at hh
    exact hh
  · intro q _hq
    have hk := horizontal_terms_hasFiniteSupport F hx (cuspRepresentative q • z)
    apply (hk.image (fun k => (q, k))).subset
    rintro ⟨q', k⟩ ⟨hp, he⟩
    have heq : q' = q := he
    subst q'
    refine ⟨k, ?_, rfl⟩
    change F (parabolicProduct N (q, k) • z) ≠ 0 at hp
    rwa [parabolicProduct_smul] at hp

theorem periodization_horizontal_eq_fullOrbit_box {N : ℕ} (hN : 0 < N)
    {F : UpperHalfPlane → ℂ} {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (z : UpperHalfPlane) :
    PoincareBound.periodization N (horizontalPeriodization F) z =
      ∑' h : effectiveGamma0 N, F (h • z) := by
  have hs : Summable (fun p : CuspCoset N × ℤ => F (parabolicProduct N p • z)) :=
    summable_of_hasFiniteSupport (compact_orbit_terms_hasFiniteSupport hN hb hx hcut z)
  calc
    _ = ∑' q : CuspCoset N, ∑' k : ℤ, F (parabolicProduct N (q, k) • z) := by
      unfold PoincareBound.periodization horizontalPeriodization
      simp_rw [parabolicProduct_smul]
    _ = ∑' p : CuspCoset N × ℤ, F (parabolicProduct N p • z) := hs.tsum_prod.symm
    _ = _ := (parabolicProductEquiv N).tsum_eq (fun h : effectiveGamma0 N => F (h • z))

def compactOrbitSmooth {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) : smoothL2Domain N :=
  PeriodizationEnergy.smoothPeriodization hN (horizontalPeriodization_coordinateSmooth hF hx)
    (horizontalPeriodization_translate F) hb (fun _ hz => horizontalPeriodization_height_support F hcut hz)

lemma compactOrbitSmooth_eq_fullOrbit {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (z : UpperHalfPlane) :
    (compactOrbitSmooth hN hF hb hx hcut).val z = ∑' h : effectiveGamma0 N, F (h • z) :=
  periodization_horizontal_eq_fullOrbit_box hN hb hx hcut z

theorem compactOrbitSmooth_mem_formDomain {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    ∃ (hE : IntegrableOn (PeriodizationEnergy.energy
        (compactOrbitSmooth hN hF hb hx hcut).val) (congruenceDomain N))
      (v : SurfaceFormDomain hN),
      (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N (compactOrbitSmooth hN hF hb hx hcut) ∧
      FormJet.completionJet hN v = FormJet.jet (compactOrbitSmooth hN hF hb hx hcut) hE := by
  obtain ⟨v, hv, hjet, _hnorm⟩ := PeriodizationEnergy.smoothPeriodization_mem_formDomain hN
    (horizontalPeriodization_coordinateSmooth hF hx) hb
    (fun _ hz => horizontalPeriodization_height_support F hcut hz) (horizontalPeriodization_translate F)
  exact ⟨_, v, hv, hjet⟩

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CompactOrbitUnfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

def coordinateBox (A b B : ℝ) : Set UpperHalfPlane :=
  {z | z.re ∈ Icc (-A) A ∧ z.im ∈ Icc b B}

lemma isCompact_coordinateBox (A : ℝ) {b : ℝ} (hb : 0 < b) (B : ℝ) :
    IsCompact (coordinateBox A b B) := by
  have he : ((↑) : UpperHalfPlane → ℂ) '' coordinateBox A b B =
      Icc (-A) A ×ℂ Icc b B := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, hb.trans_le hz.2.1⟩, hz, rfl⟩
  apply UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr
  rw [he]
  exact isCompact_Icc.reProdIm isCompact_Icc

lemma hasCompactSupport_of_coordinateBox {F : UpperHalfPlane → ℂ} {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) : HasCompactSupport F := by
  have hK := isCompact_coordinateBox A hb B
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal
  · intro z hz
    exact ⟨abs_le.mp (hx z hz), hcut z hz⟩
  · exact hK.isClosed

theorem integral_fullOrbit {N : ℕ} {F : UpperHalfPlane → ℂ} (hF : Integrable F) :
    (∫ z in congruenceDomain N, ∑' h : effectiveGamma0 N, F (h • z)) = ∫ z, F z := by
  have hmeas (h : effectiveGamma0 N) : AEStronglyMeasurable (fun z => F (h • z))
      (volume.restrict (congruenceDomain N)) :=
    (hF.aestronglyMeasurable.comp_measurePreserving (measurePreserving_smul h volume)).restrict
  have he := (isFundamentalDomain_congruenceDomain N).lintegral_eq_tsum'' (fun z => ‖F z‖ₑ)
  have hfinite : (∑' h : effectiveGamma0 N, ∫⁻ z in congruenceDomain N, ‖F (h • z)‖ₑ) ≠ ⊤ := by
    rw [← he]
    exact hF.2.ne
  rw [integral_tsum hmeas hfinite]
  exact ((isFundamentalDomain_congruenceDomain N).integral_eq_tsum'' F hF).symm

theorem integral_compactOrbit_mul {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {A b B : ℝ} (hb : 0 < b)
    (hx : ∀ z, F z ≠ 0 → |z.re| ≤ A)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    {G : UpperHalfPlane → ℂ} (hG : Continuous G)
    (hinv : ∀ (h : effectiveGamma0 N) z, G (h • z) = G z) :
    (∫ z in congruenceDomain N, (compactOrbitSmooth hN hF hb hx hcut).val z * G z) =
      ∫ z, F z * G z := by
  have hc := hasCompactSupport_of_coordinateBox hb hx hcut
  have hi : Integrable (fun z => F z * G z) :=
    (hF.continuous.mul hG).integrable_of_hasCompactSupport hc.mul_right
  apply Eq.trans _ (integral_fullOrbit (N := N) hi)
  apply integral_congr_ae
  filter_upwards [] with z
  rw [compactOrbitSmooth_eq_fullOrbit, ← tsum_mul_right]
  apply tsum_congr
  intro h
  rw [hinv]

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/HorizontalPartition.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ContDiff

noncomputable section


def horizontalBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

def horizontalWindow (z : UpperHalfPlane) : ℂ := horizontalBump z.re

lemma horizontalWindow_coordinateSmooth : CoordinateSmooth horizontalWindow := by
  have hc : ContDiff ℝ ∞ (fun w : ℂ => (horizontalBump w.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (horizontalBump.contDiff.comp Complex.reCLM.contDiff)
  exact CoordinateSmooth.of_complex hc

lemma horizontalWindow_support (z : UpperHalfPlane) (hz : horizontalWindow z ≠ 0) : |z.re| ≤ 2 := by
  have hh : z.re ∈ Function.support horizontalBump := by
    change horizontalBump z.re ≠ 0
    exact Complex.ofReal_ne_zero.mp hz
  rw [horizontalBump.support_eq] at hh
  have ht : |z.re| < 2 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, horizontalBump] using hh
  exact ht.le

def horizontalDenominator := horizontalPeriodization horizontalWindow

lemma horizontalDenominator_re_ge_one (z : UpperHalfPlane) : 1 ≤ (horizontalDenominator z).re := by
  let k : ℤ := -⌊z.re⌋
  have hx : |(k : ℝ) + z.re| ≤ 1 := by
    have hlow := Int.floor_le z.re
    have hhigh := Int.lt_floor_add_one z.re
    dsimp only [k]
    rw [Int.cast_neg]
    rw [abs_le]
    constructor <;> linarith
  have hterm : (horizontalWindow ((k : ℝ) +ᵥ z)).re = 1 := by
    change horizontalBump (((k : ℝ) +ᵥ z).re) = 1
    apply horizontalBump.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, UpperHalfPlane.vadd_re, sub_zero,
      horizontalBump] using hx
  have hs : Summable (fun j : ℤ => horizontalWindow ((j : ℝ) +ᵥ z)) :=
    summable_of_hasFiniteSupport (horizontal_terms_hasFiniteSupport horizontalWindow horizontalWindow_support z)
  have hsum := Complex.hasSum_re hs.hasSum
  have hn := hsum.summable.le_tsum k (fun j _ => by
    change 0 ≤ horizontalBump (((j : ℝ) +ᵥ z).re)
    exact horizontalBump.nonneg)
  rw [hterm, hsum.tsum_eq] at hn
  exact hn

lemma horizontalDenominator_ne_zero (z : UpperHalfPlane) : horizontalDenominator z ≠ 0 := by
  intro hz
  have hh := horizontalDenominator_re_ge_one z
  rw [hz, Complex.zero_re] at hh
  norm_num at hh

def horizontalPartition (z : UpperHalfPlane) : ℂ := horizontalWindow z / horizontalDenominator z

lemma horizontalPartition_coordinateSmooth : CoordinateSmooth horizontalPartition := by
  intro z
  have hS := horizontalPeriodization_coordinateSmooth horizontalWindow_coordinateSmooth horizontalWindow_support z
  have hn : horizontalDenominator (UpperHalfPlane.ofComplex (z : ℂ)) ≠ 0 := by
    simpa only [UpperHalfPlane.ofComplex_apply] using horizontalDenominator_ne_zero z
  change ContDiffAt ℝ ∞ (fun w => horizontalWindow (UpperHalfPlane.ofComplex w) /
    horizontalDenominator (UpperHalfPlane.ofComplex w)) (z : ℂ)
  simpa only [div_eq_mul_inv, Pi.inv_apply] using!
    (horizontalWindow_coordinateSmooth z).mul (hS.inv hn)

lemma horizontalPartition_support (z : UpperHalfPlane) (hz : horizontalPartition z ≠ 0) : |z.re| ≤ 2 := by
  apply horizontalWindow_support z
  intro hw
  apply hz
  simp only [horizontalPartition, hw, zero_div]

theorem horizontalPartition_sum (z : UpperHalfPlane) :
    (∑' k : ℤ, horizontalPartition ((k : ℝ) +ᵥ z)) = 1 := by
  have hper (k : ℤ) : horizontalDenominator ((k : ℝ) +ᵥ z) = horizontalDenominator z :=
    horizontalPeriodization_translate horizontalWindow k z
  simp_rw [horizontalPartition, hper]
  rw [tsum_div_const]
  exact div_self (horizontalDenominator_ne_zero z)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/Hecke/Cover.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section


lemma gamma0_level_mono {N M : ℕ} (hNM : N ∣ M) :
    CongruenceSubgroup.Gamma0 M ≤ CongruenceSubgroup.Gamma0 N := by
  intro γ hγ
  have hd : (M : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
  apply CongruenceSubgroup.Gamma0_mem.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  exact (show (N : ℤ) ∣ (M : ℤ) by exact_mod_cast hNM).trans hd

theorem dilation_congruence_intertwiner {N p : ℕ} (hp : 0 < p)
    (γ : CongruenceSubgroup.Gamma0 (N * p)) :
    ∃ δ : CongruenceSubgroup.Gamma0 N, ∀ z : UpperHalfPlane,
      widthDilation hp • (γ.val • z) = δ.val • (widthDilation hp • z) := by
  have hdiv : ((N * p : ℕ) : ℤ) ∣ γ.val 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property)
  obtain ⟨k, hk⟩ := hdiv
  have hdet := Matrix.SpecialLinearGroup.det_coe γ.val
  rw [Matrix.det_fin_two] at hdet
  let δ : SL(2, ℤ) := ⟨!![γ.val 0 0, (p : ℤ) * γ.val 0 1; (N : ℤ) * k, γ.val 1 1], by
    rw [Matrix.det_fin_two_of]
    rw [hk] at hdet
    push_cast at hdet
    convert hdet using 1 <;> ring⟩
  have hδ : δ ∈ CongruenceSubgroup.Gamma0 N := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact ⟨k, rfl⟩
  have hs : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg p)
  have hc : (γ.val 1 0 : ℝ) = (N : ℝ) * (p : ℝ) * k := by
    exact_mod_cast hk
  have he : widthDilation hp * (γ.val : SL(2, ℝ)) = (δ : SL(2, ℝ)) * widthDilation hp := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change (!![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹] *
      (γ.val : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j =
      ((!![γ.val 0 0, (p : ℤ) * γ.val 0 1; (N : ℤ) * k, γ.val 1 1] :
        Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) *
          !![Real.sqrt (p : ℝ), 0; 0, (Real.sqrt (p : ℝ))⁻¹]) i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    all_goals try rw [hc]
    all_goals field_simp [hs] <;> simp only [hs2] <;> ring
  refine ⟨⟨δ, hδ⟩, fun z => ?_⟩
  have hz := congrArg (fun A : SL(2, ℝ) => A • z) he
  change (widthDilation hp * CuspNormalizer.realEmbedding γ.val) • z =
    (CuspNormalizer.realEmbedding δ * widthDilation hp) • z at hz
  simpa only [mul_smul, CuspNormalizer.realEmbedding_smul] using hz

def levelCover {N M : ℕ} (hNM : N ∣ M) : CongruenceSurface M → CongruenceSurface N :=
  Quotient.map' (fun z : UpperHalfPlane => z) (fun x y hxy => by
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp hxy
    obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective M h
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨gammaEffectiveProjection N ⟨γ.val, gamma0_level_mono hNM γ.property⟩, ?_⟩
    simpa only [gammaEffectiveProjection_smul] using hh)

lemma levelCover_measurable {N M : ℕ} (hNM : N ∣ M) : Measurable (levelCover hNM) :=
  measurable_from_quotient.mpr measurable_quotient_mk''

def dilationCover {N p : ℕ} (hp : 0 < p) : CongruenceSurface (N * p) → CongruenceSurface N :=
  Quotient.map' (fun z => widthDilation hp • z) (fun x y hxy => by
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp hxy
    obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective (N * p) h
    obtain ⟨δ, hδ⟩ := dilation_congruence_intertwiner hp γ
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨gammaEffectiveProjection N δ, ?_⟩
    rw [gammaEffectiveProjection_smul, ← hδ]
    simpa only [gammaEffectiveProjection_smul] using congrArg (fun z => widthDilation hp • z) hh)

end

end Erdos287.SpectralGap.Hecke
end
end

