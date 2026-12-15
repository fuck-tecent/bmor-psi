import Conjectures.Goldbach.Anon16Fermat5p19.ClassDirichlet
import Conjectures.Goldbach.Anon16Fermat5p19.ConcreteFE

namespace Fermat519.Mixed
noncomputable section
open NumberField
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem class_hecke
    (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^19 = 2)
    (he : ¬ Odd (Nat.card (ClassGroup (𝓞 K)))) :
    ∃ (χ : ClassGroup (𝓞 K) →* ℂ) (F : ℂ → ℂ),
      (∀ I : (Ideal (𝓞 K))⁰, I.val.IsPrime → I.val.absNorm < 8192 →
        χ (ClassGroup.mk0 I) = 1) ∧
      (∀ g, (χ g)^2 = 1) ∧ ∑ i, χ i = 0 ∧
      Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = classScale K s *
        (∑' I : (Ideal (𝓞 K))⁰, χ (ClassGroup.mk0 I) * ((I.val.absNorm:ℂ)^(-s)))) ∧
      (∀ s : ℂ, F (1 - s) = χ (δ K) * F s) ∧
      (∀ s : ℂ, ‖F (1 - s)‖ = ‖F s‖) ∧
      (∀ A B : ℝ, ∃ C : ℝ, ∀ s : ℂ, A ≤ s.re → s.re ≤ B → ‖F s‖ ≤ C) := by
  obtain ⟨χ,F,h1,h2,h3,h4,h5,hr⟩ := class_counterexample pb hd b hgen hb he
  exact ⟨χ,F,h1,h2,h3,h4,fun s hs => (h5 s hs).trans (class_mellin χ h2 hs),hr⟩

end
end Fermat519.Mixed
