import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.NoNodeCharts

open CategoryTheory AlgebraicGeometry ParshinSmoothStalk
open AlgebraicGeometry.Spec (structureSheaf)

namespace ParshinThickness

variable {R : Type} [CommRing R] {X : Scheme.{0}}

abbrev Node (f : X ⟶ Spec (.of R)) (y : X) (b : R) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ X)
    (v : Y ⟶ Spec (.of (GoldbachNode.NodeRing b))) (z : Y),
    Etale u ∧ Etale v ∧ u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) ∧
    u z = y ∧ ∀ j, GoldbachNode.coord b j ∈ (v z).asIdeal

abbrev Thick (f : X ⟶ Spec (.of R)) (P : Ideal R) (y : X) (m : ℕ) : Prop :=
  ∃ π ∈ P, π ∉ P ^ 2 ∧ Node f y (π ^ m)

private theorem spec_stalk_smooth (p : PrimeSpectrum R) :
    (StructureSheaf.toStalk R p).hom.FormallySmooth := by
  change (algebraMap R ((structureSheaf R).presheaf.stalk p)).FormallySmooth
  exact RingHom.formallySmooth_algebraMap.mpr <| Algebra.FormallySmooth.of_isLocalization
    p.asIdeal.primeCompl

theorem not_formallySmooth_of_node {f : X ⟶ Spec (.of R)} {y : X} {b : R}
    (hn : Node f y b) : ¬ (f.stalkMap y).hom.FormallySmooth := by
  obtain ⟨Y, u, v, z, hu, hv, comm, rfl, cross⟩ := hn
  intro hf
  have hu' := (u.mem_smoothLocus (x := z)).mp (by rw [u.smoothLocus_eq_top]; trivial)
  have hcompose : ((u ≫ f).stalkMap z).hom.FormallySmooth := by
    rw [Scheme.Hom.stalkMap_comp]
    exact RingHom.FormallySmooth.comp hf hu'
  let r := globalToStalk (u ≫ f) z
  let t := globalToStalk v z
  have hcomp : r = t.comp (GoldbachNode.scalar b) := by
    change globalToStalk (u ≫ f) z = _
    rw [comm, comp_specMap] <;> rfl
  have hzero (j : Fin 2) : IsLocalRing.residue _ (t (GoldbachNode.coord b j)) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal_iff v z _).mpr (cross j))
  apply GoldbachNode.no_smooth_node b r t (IsLocalRing.residue _)
    (fun a => DFunLike.congr_fun hcomp a) hzero (formallySmooth v z)
  change (globalToStalk (u ≫ f) z).FormallySmooth
  rw [globalToStalk_eq]
  exact RingHom.FormallySmooth.comp (spec_stalk_smooth ((u ≫ f) z)) hcompose

theorem positive_of_node_power {f : X ⟶ Spec (.of R)} {y : X} {π : R} {m : ℕ}
    (hn : Node f y (π ^ m)) : 0 < m := by
  by_contra! hm
  obtain rfl := Nat.eq_zero_of_le_zero hm
  obtain ⟨Y, u, v, z, hu, hv, comm, hy, cross⟩ := hn
  let I := (v z).asIdeal
  have h := I.mul_mem_right (GoldbachNode.coord (π ^ 0) 1) (cross 0)
  rw [GoldbachNode.coord_mul] at h
  have he : GoldbachNode.scalar (π ^ 0) (π ^ 0) = 1 := by simp only [pow_zero, map_one]
  rw [he] at h
  exact (v z).isPrime.ne_top (I.eq_top_iff_one.mpr h)

theorem necessary_of_thick {f : X ⟶ Spec (.of R)} {P : Ideal R} {y : X} {m : ℕ}
    (h : Thick f P y m) : ¬ (f.stalkMap y).hom.FormallySmooth ∧ 0 < m := by
  obtain ⟨π, _, _, hn⟩ := h
  exact ⟨not_formallySmooth_of_node hn, positive_of_node_power hn⟩

end ParshinThickness
