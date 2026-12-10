import Conjectures.JoshiAbc.AlpogeParshinFiniteLocalNodeSupport.NodeJets

namespace ParshinNodeObstruction

theorem double_lift {A N T k : Type*} [CommRing A] [CommRing N] [CommRing T] [Field k]
    [Algebra A N] [Algebra N T] [Algebra A T] [IsScalarTower A N T] [Algebra A k]
    [Algebra.FormallySmooth N T] [Algebra.FormallySmooth A T]
    (x y : N) (b : A) (hxy : x * y = algebraMap A N b)
    (pt : T →ₐ[A] k) (hb : algebraMap A k b = 0)
    (j : N →ₐ[A] FirstJet k) (hres : ∀ n, residue (j n) = pt (algebraMap N T n))
    (hx : j x = epsX) (hy : j y = epsY) : False := by
  let : Algebra N k := (pt.toRingHom.comp (algebraMap N T)).toAlgebra
  let : Algebra N (FirstJet k) := j.toRingHom.toAlgebra
  let point : T →ₐ[N] k := { pt.toRingHom with commutes' := fun _ => rfl }
  let projection : FirstJet k →ₐ[N] k :=
    { (residue (k := k)).toRingHom with commutes' := hres }
  let first := Algebra.FormallySmooth.liftOfSurjective point projection
    residue_surjective residue_nilpotent
  have first_on_base (n : N) : first (algebraMap N T n) = j n := first.commutes n
  let linear : T →ₐ[A] FirstJet k := { first.toRingHom with
    commutes' := fun a => by
      change first (algebraMap A T a) = algebraMap A (FirstJet k) a
      rw [IsScalarTower.algebraMap_apply A N T, first_on_base, j.commutes] }
  let cut : MixedJet k →ₐ[A] FirstJet k :=
    { (truncate (k := k)).toRingHom with commutes' := fun _ => rfl }
  have hsurj : Function.Surjective cut := truncate_surjective (k := k)
  have hnil : IsNilpotent (RingHom.ker cut.toRingHom) := truncate_nilpotent (k := k)
  let second : T →ₐ[A] MixedJet k := Algebra.FormallySmooth.liftOfSurjective
    (R := A) (A := T) (B := MixedJet k) (C := FirstJet k) linear cut hsurj hnil
  have cut_second (t : T) : truncate (second t) = first t :=
    Algebra.FormallySmooth.liftOfSurjective_apply
      (R := A) (A := T) (B := MixedJet k) (C := FirstJet k) linear cut hsurj hnil t
  apply product_of_lifts_ne_zero (a := second (algebraMap N T x)) (b := second (algebraMap N T y))
    ((cut_second _).trans ((first_on_base x).trans hx))
    ((cut_second _).trans ((first_on_base y).trans hy))
  rw [← map_mul, ← map_mul, hxy, ← IsScalarTower.algebraMap_apply A N T, second.commutes]
  rw [IsScalarTower.algebraMap_apply A k (MixedJet k), hb, map_zero]

end ParshinNodeObstruction
