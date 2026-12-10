import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Scout25NoNode
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.ParshinSmoothStalk
import Mathlib.AlgebraicGeometry.Morphisms.Etale

open CategoryTheory AlgebraicGeometry
open ParshinSmoothStalk

namespace ParshinLocalSupport

/-- An étale chart on a smooth model cannot meet the crossing locus of xy=b. -/
theorem no_node_chart {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) [Smooth f] (b : R) (u : Y ⟶ X)
    (v : Y ⟶ Spec (.of (GoldbachNode.NodeRing b))) (z : Y)
    [Etale u] [Etale v]
    (h : u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)))
    (cross : ∀ j, GoldbachNode.coord b j ∈ (v z).asIdeal) : False := by
  let r := globalToStalk (u ≫ f) z
  let t := globalToStalk v z
  let O := Y.presheaf.stalk z
  have hcomp : r = t.comp (GoldbachNode.scalar b) := by
    change globalToStalk (u ≫ f) z = _
    rw [h, comp_specMap] <;> rfl
  have hzero (j : Fin 2) : IsLocalRing.residue O (t (GoldbachNode.coord b j)) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    exact (mem_maximalIdeal_iff v z _).mpr (cross j)
  exact GoldbachNode.no_smooth_node b r t (IsLocalRing.residue O)
    (fun a => DFunLike.congr_fun hcomp a) hzero (formallySmooth v z) (formallySmooth (u ≫ f) z)

end ParshinLocalSupport
