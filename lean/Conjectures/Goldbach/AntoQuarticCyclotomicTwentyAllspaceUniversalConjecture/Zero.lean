import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Principal
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Base
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Edges

namespace Twenty

lemma represents_zero : Represents (0 : O) := by
  let _ : IsPrincipalIdealRing O := twenty_pid
  obtain ⟨I, hI⟩ := Ideal.exists_maximal O
  obtain ⟨p,hp⟩ := (inferInstance : Submodule.IsPrincipal I).principal
  have hp' : Irreducible p := by
    apply (Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField
      (NumberField.RingOfIntegers.not_isField K)).mpr
    rw [← hp]
    exact hI
  have h : Prime p := hp'.prime
  exact ⟨p,-p,h,h.neg,add_neg_cancel _⟩

end Twenty
