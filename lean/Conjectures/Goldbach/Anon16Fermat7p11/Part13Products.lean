import Conjectures.Goldbach.Anon16Fermat7p11.Part13ProductsProof
import Conjectures.Goldbach.Anon16Fermat7p11.Part13ProductsRanges

namespace F711.Relay
open NumberField
local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K D0.L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField D0.L := NumberField.of_module_finite K D0.L

/- For each prime power, verify the product in the Frobenius ideal and the individual norms. -/
theorem primeProducts :
    Short.Products Descent.L 70000 22 ∧ Short.Products D0.L 91000 154 ∧
      Short.Products D4.L 70000 22 := by
  obtain ⟨m₁⟩ := PCert.model1
  obtain ⟨m₂⟩ := PCert.model2
  obtain ⟨m₃⟩ := PCert.model3
  refine ⟨PCert.products m₁ PCert.all1 (by decide) (by decide) ?_,
    PCert.products m₂ PCert.all2 (by decide) (by decide) ?_,
    PCert.products m₃ PCert.all3 (by decide) (by decide) ?_⟩
  · intro p _ hp
    exact dvd_trans hp (by decide)
  · intro p hp h
    change p ∣ 2 * (7 * 7) at h
    rcases hp.dvd_mul.mp h with h|h
    · exact dvd_trans h (by decide)
    · exact dvd_trans (Or.elim (hp.dvd_mul.mp h) id id) (by decide)
  · intro p _ hp
    exact dvd_trans hp (by decide)

end F711.Relay
