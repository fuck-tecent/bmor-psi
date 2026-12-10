import Conjectures.Goldbach.FqMonicThreeIrreducibles.CircleMethodPart2
import Conjectures.Goldbach.FqMonicThreeIrreducibles.FiniteEntry

namespace FqMonicThree.RayApprox
open Polynomial
open scoped Classical

theorem all_nine (q:ℕ) [Fact q.Prime] (F:(ZMod q)[X]) (hf:F.Monic)
    (sm:remainingPairs q F.natDegree) :
    ∃g h k:(ZMod q)[X],g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F=g+h+k := by
  apply FqCertV3.finiteNine q F.natDegree _ F hf rfl
  unfold remainingPairs at sm;omega

/-- Exact original mathematical conclusion at one prime field; the only additional assumption
is the actual mixed finite-field character bound at this field. -/
theorem full_at_prime_of_mixed (q:ℕ) [Fact q.Prime] (F:(ZMod q)[X]) (hq:q≠2)
    (hf:F.Monic) (hd:2≤F.natDegree) (hr:HasMixedRootBound (ZMod q)) :
    ∃g h k:(ZMod q)[X],g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F=g+h+k :=
  prime_after_nine q F hq hf hd hr (all_nine q F hf)

/-- All quantifiers on the right are the frozen proposition itself. This is an implication,
not an unconditional proof of its spectral premise. -/
theorem frozen_after_mixed
    (H:∀(q:ℕ)[Fact q.Prime],q≠2 → HasMixedRootBound (ZMod q)) :
    ∀(q:ℕ)[Fact q.Prime] (F:Polynomial (ZMod q)),q≠2 → F.Monic → 2≤F.natDegree →
      ∃g h k:Polynomial (ZMod q),g.Monic ∧ h.Monic ∧ k.Monic ∧
        Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F=g+h+k := by
  intro q _ F hq hf hd
  exact full_at_prime_of_mixed q F hq hf hd (H q hq)

end FqMonicThree.RayApprox
