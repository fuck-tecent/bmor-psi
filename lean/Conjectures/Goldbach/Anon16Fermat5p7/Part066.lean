import Conjectures.Goldbach.Anon16Fermat5p7.Part016
import Conjectures.Goldbach.Anon16Fermat5p7.Part062
import Conjectures.Goldbach.Anon16Fermat5p7.Part065

namespace F57Half.Overlap
open LocalTwo
theorem hasHalving : Halving := Ideals.d7HalveAllIdeals
theorem hasResidue11 : Residue11 := F57D7.Special.eleven
theorem approxAll (I : Ideal Rational) (hi : Good I) :
    ∃ g : Fiber, g ≠ 0 ∧ ((I.comap inc).map LocalTwo.red)^11=Ideal.span {g} ∧
      ∀ n : ℕ, ∃ k : Integral, LocalTwo.red k ≠ 0 ∧ k.norm.natDegree ≤ g.norm.natDegree ∧
        ∃ t ∈ (I.comap inc)^11, ∃ e : Integral, k=t+2^n*e := by
  obtain ⟨g,hg,he⟩ := residuePrincipal hasResidue11 I hi
  exact ⟨g,hg,he,boundedApprox hasHalving hasResidue11 I hi g hg he⟩

end F57Half.Overlap
