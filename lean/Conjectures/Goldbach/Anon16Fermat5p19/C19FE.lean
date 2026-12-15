import Conjectures.Goldbach.Anon16Fermat5p19.Quadratic
import Conjectures.Goldbach.Anon16Fermat5p19.K19Complete

namespace Fermat519.Hecke
noncomputable section
open Real Complex Filter Asymptotics Set MeasureTheory NumberField
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
-- Nonzero prime ideals of small norm lie in the kernel of every class character.
theorem small_char (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^19 = 2)
    (χ : ClassGroup (𝓞 K) →* ℂ) (I : (Ideal (𝓞 K))⁰)
    (hI : I.val.IsPrime) (hn : I.val.absNorm < 8192) :
    χ (ClassGroup.mk0 I) = 1 := by
  have hp := NormCert.small_principal pb hd b hgen hb I.val
    (nonZeroDivisors.ne_zero I.property) hI hn
  rw [(ClassGroup.mk0_eq_one_iff I.property).mpr hp,map_one]

theorem possible_counterexample [Fintype (ClassGroup (𝓞 K))]
    (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^19 = 2)
    (t : ThetaData (ClassGroup (𝓞 K))) (d : ClassGroup (𝓞 K))
    (ht : ∀ i, t.τ i = d * i⁻¹)
    (he : ¬ Odd (Nat.card (ClassGroup (𝓞 K)))) :
    ∃ (χ : ClassGroup (𝓞 K) →* ℂ) (F : ℂ → ℂ),
      (∀ I : (Ideal (𝓞 K))⁰, I.val.IsPrime → I.val.absNorm < 8192 →
        χ (ClassGroup.mk0 I) = 1) ∧
      (∀ g, (χ g)^2 = 1) ∧ ∑ i, χ i = 0 ∧
      Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = ∑ i, χ i * mellin (fun y => t.θ i y - 1) s) ∧
      (∀ s : ℂ, F (1 - s) = χ d * F s) ∧
      (∀ s : ℂ, ‖F (1 - s)‖ = ‖F s‖) ∧
      (∀ A B : ℝ, ∃ C : ℝ, ∀ s : ℂ, A ≤ s.re → s.re ≤ B → ‖F s‖ ≤ C) := by
  obtain ⟨χ,F,hF⟩ := theta_quadratic t d ht (Nat.not_odd_iff_even.mp he)
  exact ⟨χ,F,small_char pb hd b hgen hb χ,hF⟩

end
end Fermat519.Hecke
