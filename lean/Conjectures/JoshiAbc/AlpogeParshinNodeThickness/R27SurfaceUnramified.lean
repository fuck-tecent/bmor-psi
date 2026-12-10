import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfaceHessian
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.R27SurfaceDerivations
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Gate27CriticalTaylor

open Algebra MvPolynomial

namespace ParshinThickness.Surface

variable {A B W T : Type} [CommRing A] [CommRing B] [CommRing W] [CommRing T]
    [Algebra A B] [Algebra A W] [Algebra A T]

theorem unramified_after_extension (e : B →ₐ[A] W) (he : e.FormallyUnramified)
    (I : Ideal B) (J : Ideal W) (hIJ : I.map e.toRingHom ≤ J)
    (hu : FormallyUnramified A (B ⧸ I)) : FormallyUnramified A (W ⧸ J) := by
  let q := Ideal.quotientMapₐ J e (Ideal.map_le_iff_le_comap.mp hIJ)
  have hq : q.FormallyUnramified := by
    apply RingHom.FormallyUnramified.of_comp (f := Ideal.Quotient.mk I)
    rw [show q.toRingHom.comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk J).comp e.toRingHom from rfl]
    exact he.comp (RingHom.FormallyUnramified.of_surjective Ideal.Quotient.mk_surjective)
  apply RingHom.formallyUnramified_algebraMap.mp
  rw [← q.comp_algebraMap]
  exact (RingHom.formallyUnramified_algebraMap.mpr hu).comp hq

theorem unramified_back_across_cut (e : B →ₐ[A] W) (he : e.FormallyUnramified)
    (cut : T →ₐ[A] W) (surj : Function.Surjective cut) (I : Ideal B) (J : Ideal T)
    (hk : RingHom.ker cut.toRingHom ≤ J) (hIJ : I.map e.toRingHom ≤ J.map cut.toRingHom)
    (hu : FormallyUnramified A (B ⧸ I)) : FormallyUnramified A (T ⧸ J) := by
  let π := Ideal.Quotient.mkₐ A J
  have hk' : RingHom.ker cut.toRingHom ≤ RingHom.ker π.toRingHom := by
    simpa [π, Ideal.mk_ker] using hk
  let l := AlgHom.liftOfSurjective cut surj π hk'
  have hl : Function.Surjective l := AlgHom.liftOfSurjective_surjective cut surj π hk' Ideal.Quotient.mk_surjective
  have vanish : I.map (l.comp e).toRingHom ≤ ⊥ := by
    change I.map (l.toRingHom.comp e.toRingHom) ≤ ⊥
    rw [← Ideal.map_map]
    apply (Ideal.map_mono hIJ).trans
    rw [Ideal.map_map]
    change J.map (l.comp cut).toRingHom ≤ ⊥
    rw [AlgHom.liftOfSurjective_comp]
    exact le_of_eq (Ideal.map_quotient_self J)
  have h0 := unramified_after_extension (l.comp e) (he.comp (.of_surjective hl)) I ⊥ vanish hu
  exact FormallyUnramified.of_surjective (AlgEquiv.quotientBot A (T ⧸ J)).toAlgHom
    (AlgEquiv.quotientBot A (T ⧸ J)).surjective

variable {n : ℕ} (P : Presentation A B (Fin (n+1+1)) (Fin (n+1))) (i : Fin (n+1))
    (a : Fin (n+1+1)) (j : Fin (n+1))

noncomputable abbrev surfacePoly : P.Ring →ₐ[A] LocalSurface P i a j :=
  (IsScalarTower.toAlgHom A (Ambient P i) (LocalSurface P i a j)).comp (Ideal.Quotient.mkₐ A _)

noncomputable abbrev axis (l : Fin 2) : Derivation A (LocalSurface P i a j) (LocalSurface P i a j) :=
  coordinateDerivation _ (etale_planeCoords P i a j) l

theorem critical_quotient_unramified (d : Derivation A B B)
    (hd : ∀ p, d (aeval P.val p) = aeval P.val (ParshinJacobian.determinant P.relation p))
    (hu : FormallyUnramified A (B ⧸ Ideal.span (Set.range d))) :
    FormallyUnramified A (LocalSurface P i a j ⧸
      criticalIdeal (axis P i a j 0) (axis P i a j 1) (localEquation P i a j)) := by
  let t := cut P i a j
  let g := surfacePoly P i a j
  let e := IsScalarTower.toAlgHom A B (LocalCurve P i a j)
  let x := axis P i a j 0
  let y := axis P i a j 1
  let F := localEquation P i a j
  have comm : t.comp g = e.comp (aeval P.val) := by
    ext l
    change IsLocalization.Away.map _ _ _ _
      (algebraMap (Ambient P i) _ (Ideal.Quotient.mk _ (X l))) = _
    rw [IsLocalization.Away.map, IsLocalization.map_eq]
    rfl
  have rel (l) : g (P.relation (i.succAbove l)) = 0 := by
    change algebraMap (Ambient P i) _ (Ideal.Quotient.mk _ _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self l) :
      P.relation (i.succAbove l) ∈ ideal P i), map_zero]
  have unit : IsUnit ((curveJacobian27 P e).submatrix i.succAbove (a.succAbove ∘ j.succAbove)).det := by
    have H := RingHom.map_det_submatrix (e.comp (aeval P.val)).toRingHom (Square.jacPolys P)
      i.succAbove (a.succAbove ∘ j.succAbove)
    rw [← show (curveJacobian27 P e).submatrix i.succAbove (a.succAbove ∘ j.succAbove) =
      ((Square.jacPolys P).map (e.comp (aeval P.val)).toRingHom).submatrix
      i.succAbove (a.succAbove ∘ j.succAbove) from rfl] at H
    rw [← H]
    change IsUnit ((e.comp (aeval P.val)) (Square.pivotPoly P i a j))
    rw [← comm]
    change IsUnit (t (algebraMap (Ambient P i) _ (Ideal.Quotient.mk _ _)))
    rw [Square.quotient_pivotPoly]
    exact (IsLocalization.Away.algebraMap_isUnit _).map t.toRingHom
  have deriv (l b : Fin 2) :
      axis P i a j l (planeCoords P i a j b) = (Pi.single l 1 : Fin 2 → _) b :=
    coordinateDerivation_apply _ _ _ _
  have hx : t (x (g (X a))) = 1 ∧ t (x (g (X (a.succAbove j)))) = 0 := by
    have h0 := congrArg t (deriv 0 0)
    have h1 := congrArg t (deriv 0 1)
    exact ⟨by simpa [x, g, surfacePoly, coordinate, Pi.single_apply] using h0,
      by simpa [x, g, surfacePoly, coordinate, Pi.single_apply] using h1⟩
  have hy : t (y (g (X a))) = 0 ∧ t (y (g (X (a.succAbove j)))) = 1 := by
    have h0 := congrArg t (deriv 1 0)
    have h1 := congrArg t (deriv 1 1)
    exact ⟨by simpa [y, g, surfacePoly, coordinate, Pi.single_apply] using h0,
      by simpa [y, g, surfacePoly, coordinate, Pi.single_apply] using h1⟩
  have hideal := chart_ideal_on_transversal_surface P d hd i a j e g t comm rel unit x y hx hy
  apply unramified_back_across_cut e _ t (cut_surj P i a j) _ _ _ _ hu
  · exact RingHom.formallyUnramified_algebraMap.mpr
      (FormallyUnramified.of_isLocalization (Submonoid.powers (toCurve P i (minor P i a j))))
  · rw [cut_ker]
    apply Ideal.span_mono
    exact Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  · rw [hideal, Ideal.map_span]
    apply Ideal.span_mono
    rintro _ (rfl | h)
    · exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_insert _ _),rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),rfl⟩

end ParshinThickness.Surface
