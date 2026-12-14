import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaContinuation
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealResidueCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinLatticeIdealIndex

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original module DirichletL/Hecke/IdealBridge. SPDX-License-Identifier: Apache-2.0. -/

namespace OAI.SevenEighths.HeckeFamily

noncomputable section

private instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

def idealCoeff (χ : Character) : Ideal O →*₀ ℂ :=
  IdealCharacter.ofResidue χ.modulus χ.residue χ.unit_trivial

theorem idealCoeff_span (χ : Character) {z : O} (hz : z ≠ 0) :
    idealCoeff χ (Ideal.span {z}) = elementCoeff χ z :=
  IdealCharacter.ofResidue_span χ.modulus χ.residue χ.unit_trivial hz

def idealTerm (χ : Character) (s : ℂ) (I : Ideal O) : ℂ :=
  idealCoeff χ I / (I.absNorm : ℂ) ^ s

def LFunction (χ : Character) (s : ℂ) : ℂ := continuedLattice χ s / 6

theorem LFunction_eq_weighted_ideal_tsum (χ : Character) (a : Ideal O →*₀ ℂ)
    (ha : ∀ z : O, z ≠ 0 → a (Ideal.span {z}) = elementCoeff χ z)
    {s : ℂ} (hs : 1 < s.re) : LFunction χ s = ∑' I : Ideal O, a I * (I.absNorm : ℂ) ^ (-s) := by
  classical
  obtain ⟨hCoordinates, hNorm, hIndex⟩ :=
    Conjectures.EmberEdisonNumberTheory.OaiEisensteinLatticeIdealIndex
  have hs₀ : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  let w := fun I : Ideal O => a I * (I.absNorm : ℂ) ^ (-s)
  let f := fun z : O => w (Ideal.span {z})
  let e : (ℤ × ℤ) ≃ O := Equiv.ofBijective (fun n => coordinateElement n.1 n.2) hCoordinates
  have hz : f 0 = 0 := by
    change a (Ideal.span {(0 : O)}) * _ = 0
    rw [Ideal.span_singleton_zero, ← Ideal.zero_eq_bot, map_zero, zero_mul]
  have he (n : ℤ × ℤ) : f (e n) = elementCoeff χ (e n) /
      (EisensteinTheta.normForm n.1 n.2 : ℂ) ^ s := by
    have hN : ((Ideal.span {e n}).absNorm : ℝ) = EisensteinTheta.normForm n.1 n.2 := hNorm n.1 n.2
    rw [← hN, Complex.ofReal_natCast]
    by_cases hn : e n = 0
    · rw [hn, hz]
      simp [Ideal.absNorm_bot, Complex.zero_cpow hs₀]
    · change w (Ideal.span {e n}) = _
      dsimp only [w]
      rw [ha _ hn, Complex.cpow_neg, div_eq_mul_inv]
  have hT : HasSum f (continuedLattice χ s) := by
    apply e.hasSum_iff.mp
    change HasSum (fun n : ℤ × ℤ => f (e n)) _
    simp_rw [he]
    change HasSum (fun n : ℤ × ℤ => elementCoeff χ (coordinateElement n.1 n.2) /
      (EisensteinTheta.normForm n.1 n.2 : ℂ) ^ s) (continuedLattice χ s)
    simpa only [periodicCoeff_eq_elementCoeff, continuedLattice] using
      HeckeTheta.latticeL_hasSum (coefficients χ) hs
  unfold LFunction
  apply (div_eq_iff (by norm_num : (6 : ℂ) ≠ 0)).2
  calc
    continuedLattice χ s = ∑' z : O, f z := hT.tsum_eq.symm
    _ = 6 * ∑' I : Ideal O, w I := hIndex f w hT.summable hz fun _ => rfl
    _ = _ := mul_comm _ _

theorem LFunction_eq_ideal_tsum (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s = ∑' I : Ideal O, idealTerm χ s I := by
  rw [LFunction_eq_weighted_ideal_tsum χ (idealCoeff χ) (fun _ => idealCoeff_span χ) hs]
  simp only [idealTerm, Complex.cpow_neg, div_eq_mul_inv]

theorem LFunction_differentiableAt (χ : Character) {s : ℂ}
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1 ∨ χ.residue ≠ 1) : DifferentiableAt ℂ (LFunction χ) s := by
  apply DifferentiableAt.div_const
  rcases hs₁ with hs₁ | hχ
  · exact continuedLattice_differentiableAt χ hs₀ (Or.inl hs₁)
  · exact HeckeCharacterAnalytic.continuedLattice_differentiableAt_nonprincipal χ hχ hs₀

theorem LFunction_entire_nonprincipal (χ : Character) (hχ : χ.residue ≠ 1) :
    Differentiable ℂ (LFunction χ) :=
  (HeckeCharacterAnalytic.continuedLattice_entire_nonprincipal χ hχ).div_const 6

end

end OAI.SevenEighths.HeckeFamily

theorem Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaIdealSeries :
    ∀ (χ : OAI.SevenEighths.HeckeFamily.Character) (a : Ideal OAI.SevenEighths.HeckeFamily.O →*₀ ℂ),
      (∀ z : OAI.SevenEighths.HeckeFamily.O, z ≠ 0 → a (Ideal.span {z}) = OAI.SevenEighths.HeckeFamily.elementCoeff χ z) →
      ∀ s : ℂ, 1 < s.re → OAI.SevenEighths.HeckeFamily.continuedLattice χ s / 6 =
        ∑' I : Ideal OAI.SevenEighths.HeckeFamily.O, a I * (I.absNorm : ℂ) ^ (-s) := by
  intro χ a ha s hs
  exact OAI.SevenEighths.HeckeFamily.LFunction_eq_weighted_ideal_tsum χ a ha hs
