import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Scout25Infinitesimal
import Mathlib.RingTheory.Smooth.Basic

namespace GoldbachNode

open Polynomial
variable {R k S : Type*} [CommRing R] [Field k] [Algebra R k] [CommRing S] [Algebra R S]

theorem nilpotent_ker_truncate {n m : ℕ} (h : n ≤ m) (h' : m ≤ n * 2) :
    IsNilpotent (RingHom.ker (truncate k h)) := by
  refine ⟨2, ?_⟩
  rw [truncate, Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  apply Ideal.map_mk_eq_bot_of_le
  rw [truncIdeal, Ideal.span_singleton_pow, ← pow_mul]
  exact truncIdeal_antitone k h'

/-- The small-extension test for lack of smoothness. Two crossing coordinates
can lift the closed point to the dual numbers together but cannot both lift
to third-order truncation while preserving their product. -/
theorem not_formallySmooth_of_truncated_node (x y : S)
    (hxy : ∀ f : S →ₐ[R] Trunc k 3, f x * f y = 0)
    (u : S →ₐ[R] Trunc k 2) (hx : u x = eps k 2) (hy : u y = eps k 2) :
    ¬ Algebra.FormallySmooth R S := by
  intro hS
  let q := Ideal.Quotient.factorₐ R (truncIdeal_antitone k (by decide : 2 ≤ 3))
  have hsurj : Function.Surjective q := Ideal.Quotient.factor_surjective (truncIdeal_antitone k (by decide : 2 ≤ 3))
  have hnil : IsNilpotent (RingHom.ker q.toRingHom) :=
    nilpotent_ker_truncate (by decide : 2 ≤ 3) (by decide)
  let v := Algebra.FormallySmooth.liftOfSurjective u q hsurj hnil
  have h (z : S) : truncate k (by decide : 2 ≤ 3) (v z) = u z :=
    Algebra.FormallySmooth.liftOfSurjective_apply u q hsurj hnil z
  exact (lifts_mul_ne_zero k ((h x).trans hx) ((h y).trans hy)) (hxy v)

end GoldbachNode

