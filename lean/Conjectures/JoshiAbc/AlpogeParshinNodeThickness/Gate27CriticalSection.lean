import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27CriticalSystem
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfacePoint

open MvPolynomial Algebra
namespace ParshinThickness

variable {A B k : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Field k] [Algebra A k] {n : ℕ}
variable (P : Presentation A B (Fin (n+1+1)) (Fin (n+1)))
    (i : Fin (n+1)) (a : Fin (n+1+1)) (j : Fin (n+1))

noncomputable def criticalAmbient27 : Surface.Ambient P i →ₐ[A] Plane.SystemEtaleRing (criticalSystem27 P i a j) :=
  Ideal.Quotient.liftₐ _ (aeval (criticalSystemCoord27 P i a j)) (by
    change Surface.ideal P i ≤ RingHom.ker (aeval (criticalSystemCoord27 P i a j)).toRingHom
    apply Ideal.span_le.mpr
    rintro p ⟨l,rfl⟩
    exact criticalSystemCoord27_vanish P i a j l.succ.succ)

noncomputable abbrev criticalPivot27 :=
  criticalAmbient27 P i a j (Surface.minor P i a j)

noncomputable abbrev CriticalBase27 := Localization.Away (criticalPivot27 P i a j)

instance criticalBase27Etale : Algebra.Etale A (CriticalBase27 P i a j) := by
  let E := Plane.SystemEtaleRing (criticalSystem27 P i a j)
  have : Algebra.Etale A E := Plane.systemEtale _
  exact Algebra.Etale.comp A E _

noncomputable def criticalSurface27 : Surface.LocalSurface P i a j →ₐ[A] CriticalBase27 P i a j :=
  IsLocalization.Away.mapₐ _ _ (criticalAmbient27 P i a j) (Surface.minor P i a j)

noncomputable def criticalCoordinate27 (l : Fin (n+1+1)) : CriticalBase27 P i a j :=
  algebraMap (Plane.SystemEtaleRing (criticalSystem27 P i a j)) _
    (criticalSystemCoord27 P i a j l)

theorem criticalCoordinate27_ambient (p : P.Ring) :
    criticalSurface27 P i a j (algebraMap (Surface.Ambient P i) _ (Ideal.Quotient.mk _ p)) =
      aeval (criticalCoordinate27 P i a j) p := by
  let E := Plane.SystemEtaleRing (criticalSystem27 P i a j)
  let l := IsScalarTower.toAlgHom A E (CriticalBase27 P i a j)
  have he : aeval (criticalCoordinate27 P i a j) = l.comp (aeval (criticalSystemCoord27 P i a j)) := by
    ext k
    simp [criticalCoordinate27, l, E]
  rw [he]
  simp only [criticalSurface27, IsLocalization.Away.mapₐ_apply, IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

theorem criticalCoordinate27_zero (l : Fin (n+1+1)) :
    aeval (criticalCoordinate27 P i a j) (criticalSystem27 P i a j l) = 0 := by
  let E := Plane.SystemEtaleRing (criticalSystem27 P i a j)
  let k := IsScalarTower.toAlgHom A E (CriticalBase27 P i a j)
  have he : aeval (criticalCoordinate27 P i a j) = k.comp (aeval (criticalSystemCoord27 P i a j)) := by
    ext l
    simp [criticalCoordinate27, k, E]
  rw [he, AlgHom.comp_apply, criticalSystemCoord27_vanish, map_zero]

theorem critical_surface_point (q : B →ₐ[A] k) (hm : ∀ l, q (maximalMinor P l) = 0)
    (hu : IsUnit ((curveJacobian27 P q).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det)
    (hun : Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range (maximalMinor P)))) :
    ∃ e : CriticalBase27 P i a j →ₐ[A] k, ∀ l, e (criticalCoordinate27 P i a j l) = q (P.val l) := by
  obtain ⟨s,hs⟩ := critical_system_etale_lift P i a j q hm hu hun
  have he : s.comp (criticalAmbient27 P i a j) = q.comp (Surface.toCurve P i) := by
    apply AlgHom.ext
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hpoly : s.comp (aeval (criticalSystemCoord27 P i a j)) = q.comp (aeval P.val) := by
      ext l
      simpa using hs l
    exact AlgHom.congr_fun hpoly p
  have hunit : IsUnit (s (criticalPivot27 P i a j)) := by
    change IsUnit ((s.comp (criticalAmbient27 P i a j)) (Surface.minor P i a j))
    rw [he, AlgHom.comp_apply, Surface.minor_at_point]
    exact hu
  refine ⟨IsLocalization.Away.liftAlgHom (criticalPivot27 P i a j) hunit, fun l => ?_⟩
  change IsLocalization.Away.lift _ hunit (algebraMap _ _ _) = _
  rw [IsLocalization.Away.lift_eq]
  exact hs l

end ParshinThickness
