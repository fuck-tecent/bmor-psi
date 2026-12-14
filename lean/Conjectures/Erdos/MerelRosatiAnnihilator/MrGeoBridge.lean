import Conjectures.Erdos.MerelRosatiAnnihilator.MrGeoLaw
import Conjectures.Erdos.MerelFrobeniusDegree.B24
import Conjectures.Erdos.MerelFrobeniusDegree.B16
import Conjectures.Erdos.MerelFrobeniusDegree.S06

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization

namespace MrGeo

def Para {K : Type} [Field K] {A : Over (Spec (.of K))} [IrreducibleSpace A.left]
    (G : PointLaw A) : Prop :=
  let _ := G.group A
  ∀ (E : Movable A.left) (L : GermLine A.left), SymmetricPair G L E.val →
    ∀ f t : A ⟶ A,
      Trivial ((linePull (f+t).left L * linePull (f-t).left L) /
        (linePull f.left L * linePull f.left L * (linePull t.left L * linePull t.left L)))

theorem bridge {K : Type} [Field K] [Fintype K] {g : ℕ}
    {X : Over (Spec (.of K))} [IsProper X.hom] [GeometricallyConnected X.hom]
    [AlgebraicGeometry.IsReduced X.left] (G : PointLaw X) (hg : 1 ≤ g)
    (hdim : topologicalKrullDim X.left = g) (F : X ⟶ X) (hF : FrobeniusOnStalks F)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsIntegral K Ω]
    (hp : let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
          let _ := baseChange_irreducible k G
          Para (baseChangeLaw G k)) :
    let _ := G.group X
    ∃ B : (X ⟶ X) → ℤ, B 0 = 0 ∧
      (∀ f, 0 ≤ B f) ∧
      (∀ f, (0 : X ⟶ X) ≫ f = 0 → B f = 0 → f = 0) ∧
      (∀ f, (0 : X ⟶ X) ≫ f = 0 → B (-f) = B f) ∧
      (∀ f t, (0 : X ⟶ X) ≫ f = 0 → (0 : X ⟶ X) ≫ t = 0 →
        B (f+t) + B (f-t) = 2*B f + 2*B t) ∧
      (∀ f, (0 : X ⟶ X) ≫ f = 0 → B (f ≫ F) = (Fintype.card K : ℤ)*B f) := by
  let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let Y := (Over.pullback k).obj X
  let P := baseChangeLaw G k
  have := geometricallyReduced_finiteField X.hom
  have : IsIntegral X.left := group_integral G
  have : IsIntegral Y.left := group_family_integral G k
  have : IsProper Y.hom := baseChange_proper k X
  let _ := G.group X
  let _ := P.group Y
  have hy : topologicalKrullDim Y.left = g := dim_baseChange_eq Ω (A := X) hdim
  obtain ⟨H,L,hL,h0⟩ := seed G
  let E := movableBaseChange (A := X) H k
  let M := linePull (pullback.fst X.hom k) L
  have hs : SymmetricPair P M E.val := hL.baseChange k
  have hE : Avoids P E.val := avoids_baseChange G h0 k
  have he : E.val.comap ((Over.pullback k).map F).left = E.val ^ Fintype.card K := by
    have h := comap_frobenius_pow_baseChange F hF H.val (movable_principal H) 1 k
    rw [pow_one,pow_one] at h
    exact h
  have hz (f : X ⟶ X) (hf : (0 : X ⟶ X) ≫ f = 0) :
      (0 : Y ⟶ Y) ≫ (Over.pullback k).map f = 0 := by
    rw [← baseChange_map_zero G k X, ← Functor.map_comp, hf]
  refine ⟨fun f => cost P hg hy E ((Over.pullback k).map f), ?_,
    fun _ => cost_nonneg P hg hy E _, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [baseChange_map_zero G k X]
    exact cost_zero P hg hy E hE
  · intro f hf hc
    apply injective_baseChange k X
    dsimp only
    rw [baseChange_map_zero G k X]
    exact cost_definite P hg hy E hE hs.2.1 _ (hz _ hf) hc
  · intro f hf
    dsimp only
    rw [baseChange_map_neg G k f]
    exact cost_even P hg hy E hE hs _ (hz _ hf)
  · intro f t hf ht
    dsimp only
    rw [baseChange_map_add G k f t, baseChange_map_sub G k f t]
    exact cost_parallelogram P hg hy E hE hs _ _ (hp E M hs _ _) (hz _ hf) (hz _ ht)
  · intro f hf
    dsimp only
    rw [Functor.map_comp]
    exact cost_scale P hg hy E hE he _ (hz _ hf)

end MrGeo
