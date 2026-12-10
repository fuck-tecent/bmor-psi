import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartSpec
import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartBase

/-!
# Assembly of the node chart from the sub-blocks (PG3, block N0)
-/

open CategoryTheory AlgebraicGeometry

namespace ParshinFibre.NodeSpec

theorem mem_basicOpen_of_not_mem {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) {y : X}
    (hy : y ∈ U) (g : Γ(X, U)) (hg : g ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal) :
    y ∈ X.basicOpen g := by
  have h1 : hU.primeIdealOf ⟨y, hy⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g := by
    rw [hU.fromSpec_preimage_basicOpen]
    exact hg
  have h2 := h1
  change hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) ∈ X.basicOpen g at h2
  rwa [hU.fromSpec_primeIdealOf] at h2

theorem nodeChart_of_blocks (h1 : GeomToAlgStmt) (h2 : LciStmt) (h3 : UnramStmt) :
    NodeChartStmt := by
  intro E A _ _ _ _ _ _ C t _ _ _ X f i hc hp hfl hg y hy
  obtain ⟨U, hU, hyU, hset, hall, hns, hnode⟩ := h1 E A C t X f i hc hp hfl hg y hy
  letI : Algebra A Γ(X, U) := sectionsAlgebra f U
  obtain ⟨g, hgP, n, ⟨Pr⟩⟩ := h2 E A Γ(X, U) hset _ hns hnode
  have hun := h3 E A Γ(X, U) hset g n Pr (fun Q _ _ => hall Q)
  have hA : NodeChartShell.AlgChart A (Localization.Away g) := ⟨n, Pr, hun⟩
  have hle : U ≤ (TopologicalSpace.Opens.map f.base).obj ⊤ := le_top
  letI : Algebra Γ(Spec (.of A), ⊤) Γ(X, U) := (f.appLE ⊤ U hle).hom.toAlgebra
  letI : Algebra A Γ(Spec (.of A), ⊤) := (Scheme.ΓSpecIso (.of A)).inv.hom.toAlgebra
  have : IsScalarTower A Γ(Spec (.of A), ⊤) (Localization.Away g) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      rw [IsScalarTower.algebraMap_apply A Γ(X, U) (Localization.Away g),
        IsScalarTower.algebraMap_apply Γ(Spec (.of A), ⊤) Γ(X, U) (Localization.Away g)]
      rfl)
  have hsurj : Function.Surjective (algebraMap A Γ(Spec (.of A), ⊤)) := by
    intro x
    refine ⟨(Scheme.ΓSpecIso (.of A)).hom.hom x, ?_⟩
    change (Scheme.ΓSpecIso (.of A)).inv.hom ((Scheme.ΓSpecIso (.of A)).hom.hom x) = x
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id]
    rfl
  have hR := NodeChartBase.algChart_of_surjective hsurj hA
  obtain ⟨δ, hδ⟩ := NodeChartShell.chart_basicOpen f U ⊤ hle hU (isAffineOpen_top _) g hR
  exact ⟨X.basicOpen g, δ, mem_basicOpen_of_not_mem hU hyU g hgP, hδ⟩

end ParshinFibre.NodeSpec
