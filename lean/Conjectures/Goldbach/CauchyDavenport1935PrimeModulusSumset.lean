import Mathlib

namespace Conjectures.Goldbach.CauchyDavenport1935PrimeModulusSumsetAux

open scoped Pointwise

theorem main (p : ℕ) (hp : Nat.Prime p) (inst : DecidableEq (ZMod p)) (A B : Finset (ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤
      (@Finset.image _ _ inst (fun x : ZMod p × ZMod p => x.1 + x.2) (A.product B)).card := by
  obtain rfl : inst = ZMod.decidableEq p := Subsingleton.elim _ _
  have h := ZMod.cauchy_davenport hp hA hB
  rw [← Finset.image_add_product] at h
  exact h

end Conjectures.Goldbach.CauchyDavenport1935PrimeModulusSumsetAux

theorem Conjectures.Goldbach.CauchyDavenport1935PrimeModulusSumset : (letI := Classical.propDecidable;
∀ p : ℕ, Nat.Prime p →
  ∀ A B : Finset (ZMod p), A.Nonempty → B.Nonempty →
    min p (A.card + B.card - 1) ≤
      ((A.product B).image (fun x : ZMod p × ZMod p => x.1 + x.2)).card) := by
  intro p hp A B hA hB
  exact Conjectures.Goldbach.CauchyDavenport1935PrimeModulusSumsetAux.main p hp _ A B hA hB
