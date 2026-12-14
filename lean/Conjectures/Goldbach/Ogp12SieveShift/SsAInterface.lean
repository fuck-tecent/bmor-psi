import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped Classical
open GaussianChen Finset Filter

def SsRay : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ᶠ X : ℕ in atTop,
  ∀ d : GaussianInt, d ≠ 0 → (gnorm d : ℝ) ≤ (X : ℝ)^2 →
  ∀ E : GMod d → Prop, (∀ x, E x → IsUnit x) →
    (∀ x y z t, E x → E y → E z → x*y = z*t → E t) →
  |(∑ p ∈ (gPrimeBall X).filter (fun p => E (gModMk d p)), Real.log (gnorm p:ℝ)) -
    4 * gTheta X * (Nat.card {u : (GMod d)ˣ // E u.val} : ℝ) / (Nat.card (GMod d)ˣ : ℝ)|
    ≤ (X:ℝ)^(1/2+ε)

end Conjectures.Goldbach.Ogp12SieveShift_aux
