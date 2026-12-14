import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.ZwsSharp.Box
import Conjectures.Goldbach.ZwsSharp.SmallTransfer

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: SmallVerified, BoxVerified. Grouped and scoped for this proof. -/
/- SmallVerified.lean -/
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Filter
open scoped Classical

theorem character_estimate : AbscissaBound := by
  intro A B hA hB
  obtain ⟨M,hM,x₀,h₀,h⟩ := OAI.LargePrimeGaps.siegelWalfisz A B hA hB
  refine ⟨M,hM,x₀,h₀,?_⟩
  intro x hx d hd hq χ hχ hne
  have hh := h x hx d hd hq χ hχ
  simpa only [OAI.LargePrimeGaps.primeCharacterError,
    OAI.LargePrimeGaps.primeCharacterPrefix,ite_eq_right hne,sub_zero,mul_comm] using hh

theorem small_verified : SmallInput :=
  small_of_log (log_input character_estimate)

end SpectralChen.Boxes
end
end


/- BoxVerified.lean -/
section
noncomputable section
namespace SpectralChen.Boxes
open Finset Filter SpectralChen.Matrix
open scoped Topology

theorem uniform_verified : Uniform := boxes small_verified

theorem estimate_verified (f : Sample) {δ B C : ℝ} {J : ℕ}
    (hδ : 0 < δ) (hB : 1 ≤ B)
    (hf : ∀ᶠ N in evenInfinity, IsFamily N δ B J (f N))
    (hm : ∀ᶠ N in evenInfinity, (∑ m ∈ center N, |f N m|) ≤ C*volume N) :
    ∃ (r : ℕ → ℕ) (E : ℕ → ℝ), Tendsto r evenInfinity atTop ∧
      (∀ᶠ N in evenInfinity, |E N| ≤ C) ∧
      Tendsto (normError (error f r E)) evenInfinity (𝓝 0) :=
  uniform_verified.estimate f hδ hB hf hm

end SpectralChen.Boxes
end
end
