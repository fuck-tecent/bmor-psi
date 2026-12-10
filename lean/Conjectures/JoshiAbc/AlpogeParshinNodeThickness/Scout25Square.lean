import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Scout25SmoothTest
import Mathlib.RingTheory.RingHom.Smooth

namespace GoldbachNode

/-- A lifting square for formally smooth maps stated solely in terms of ring
homomorphisms, so stalk-induced algebra structures need no transport. -/
theorem ring_lift {A B P Q : Type*} [CommRing A] [CommRing B] [CommRing P] [CommRing Q]
    (f : A →+* B) (hf : f.FormallySmooth) (a : A →+* P) (b : B →+* Q)
    (p : P →+* Q) (hp : Function.Surjective p) (hker : IsNilpotent (RingHom.ker p))
    (hsq : p.comp a = b.comp f) :
    ∃ l : B →+* P, p.comp l = b ∧ l.comp f = a := by
  letI := f.toAlgebra
  letI := a.toAlgebra
  letI := (b.comp f).toAlgebra
  letI : Algebra.FormallySmooth A B := hf
  let b' : B →ₐ[A] Q := { b with commutes' := fun _ => rfl }
  let p' : P →ₐ[A] Q := { p with commutes' := fun t => DFunLike.congr_fun hsq t }
  let l := Algebra.FormallySmooth.liftOfSurjective b' p' hp hker
  refine ⟨l.toRingHom, ?_, ?_⟩
  · exact RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply b' p' hp hker)
  · exact RingHom.ext l.commutes

/-- Two-stage small-extension obstruction to a smooth source at an ordinary
node. The maps to first and second truncations encode the given closed point
and the infinitesimal direction (x,y) = (epsilon,epsilon) respectively. -/
theorem obstruction_of_two_lifts {R T S k : Type*}
    [CommRing R] [CommRing T] [CommRing S] [Field k]
    (r : R →+* S) (t : T →+* S) (hs : t.FormallySmooth)
    (c : R) (x y : T) (hrel : r c = t x * t y)
    (u : T →+* Trunc k 2) (b : S →+* Trunc k 1) (a : R →+* Trunc k 3)
    (hsq : (truncate k (by decide : 1 ≤ 2)).comp u = b.comp t)
    (hx : u x = eps k 2) (hy : u y = eps k 2) (hc : a c = 0)
    (hbase : ∀ l : S →+* Trunc k 2, l.comp t = u →
      (truncate k (by decide : 2 ≤ 3)).comp a = l.comp r) :
    ¬ r.FormallySmooth := by
  intro hr
  obtain ⟨l, _, hlt⟩ := ring_lift t hs u b (truncate k (by decide : 1 ≤ 2))
    (Ideal.Quotient.factor_surjective (truncIdeal_antitone k (by decide : 1 ≤ 2)))
    (nilpotent_ker_truncate (by decide : 1 ≤ 2) (by decide)) hsq
  obtain ⟨v, hpv, hvr⟩ := ring_lift r hr a l (truncate k (by decide : 2 ≤ 3))
    (Ideal.Quotient.factor_surjective (truncIdeal_antitone k (by decide : 2 ≤ 3)))
    (nilpotent_ker_truncate (by decide : 2 ≤ 3) (by decide)) (hbase l hlt)
  have h (z : T) : truncate k (by decide : 2 ≤ 3) (v (t z)) = u z :=
    (DFunLike.congr_fun hpv (t z)).trans (DFunLike.congr_fun hlt z)
  apply lifts_mul_ne_zero k ((h x).trans hx) ((h y).trans hy)
  rw [← map_mul, ← hrel]
  exact (DFunLike.congr_fun hvr c).trans hc

end GoldbachNode
