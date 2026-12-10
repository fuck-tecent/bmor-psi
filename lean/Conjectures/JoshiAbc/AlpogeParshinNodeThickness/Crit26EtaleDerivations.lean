import Mathlib.RingTheory.Etale.Kaehler

open KaehlerDifferential

namespace ParshinNodeThickness

variable (R A S M : Type*) [CommRing R] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra R S] [Algebra A S] [IsScalarTower R A S]
  [AddCommGroup M] [Module R M] [Module A M] [Module S M]
  [IsScalarTower R A M] [IsScalarTower R S M] [IsScalarTower A S M]
  [Algebra.FormallyEtale A S]

/-- Restricting derivations along a formally étale map loses no derivative
information, also with coefficients in a possibly nonreduced quotient of S. -/
theorem formallyEtale_bijective_restrict_derivations :
    Function.Bijective (Derivation.compAlgebraMapL R A S M) := by
  let e := ((linearMapEquivDerivation R A (M := M)).symm.toEquiv.trans
    (LinearMap.liftBaseChangeEquiv S).toEquiv).trans
      (((tensorKaehlerEquivOfFormallyEtale R A S).arrowCongr (LinearEquiv.refl S M)).toEquiv.trans
        (linearMapEquivDerivation R S).toEquiv)
  have he (d : Derivation R A M) : (e d).compAlgebraMap A = d := by
    ext a
    change d.liftKaehlerDifferential.liftBaseChange S
      ((tensorKaehlerEquivOfFormallyEtale R A S).symm (D R S (algebraMap A S a))) = d a
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_one_tmul]
    exact Derivation.liftKaehlerDifferential_comp_D d a
  constructor
  · rintro d₁ d₂ h
    obtain ⟨d₁,rfl⟩ := e.surjective d₁
    obtain ⟨d₂,rfl⟩ := e.surjective d₂
    exact congrArg e ((he d₁).symm.trans (h.trans (he d₂)))
  · exact fun d => ⟨e d, he d⟩

end ParshinNodeThickness
