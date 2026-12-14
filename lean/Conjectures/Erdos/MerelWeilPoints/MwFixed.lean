import Mathlib
import Conjectures.Erdos.MerelFrobeniusFixed
import Conjectures.Erdos.MerelFrobeniusDegree

open CategoryTheory AlgebraicGeometry MerelFD

namespace Mw

noncomputable def base (K : Type) [Field K] : Over (Spec (.of K)) :=
  Over.mk (𝟙 (Spec (.of K)))

theorem fixed {K : Type} [Field K] [Fintype K] {X : Over (Spec (.of K))}
    (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F) :
    Set.encard (Set.univ : Set (base K ⟶ X)) =
      Set.encard {x : testObj K ⟶ X | x ≫ F = x} := by
  let q := testObj K
  let u : q ⟶ base K := Over.homMk q.hom (Category.comp_id _)
  let b : (base K ⟶ X) → (q ⟶ X) := fun y => u ≫ y
  have _ : Epi q.hom := FixedPoint19.epi (K := K) (L := AlgebraicClosure K)
  have hinj : Function.Injective b := by
    intro y z h
    apply Over.OverMorphism.ext
    apply (cancel_epi q.hom).mp
    exact congrArg (fun w : q ⟶ X => w.left) h
  rw [← hinj.encard_image, Set.image_univ]
  congr 1
  apply (Set.range_eq_iff b _).mpr
  constructor
  · intro y
    change b y ≫ F = b y
    apply Over.OverMorphism.ext
    refine (hF (b y)).trans ((Conjectures.Erdos.MerelFrobeniusFixed K X (b y)).mpr ?_)
    refine ⟨y,rfl,?_⟩
    intro z hz
    exact hinj (Over.OverMorphism.ext hz)
  · intro x hx
    change x ≫ F = x at hx
    have he := (hF x).symm.trans (congrArg (fun w : q ⟶ X => w.left) hx)
    obtain ⟨y,hy,_⟩ := (Conjectures.Erdos.MerelFrobeniusFixed K X x).mp he
    exact ⟨y, Over.OverMorphism.ext hy⟩

theorem count {K : Type} [Field K] [Fintype K] {X : Over (Spec (.of K))}
    (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))
    (hX : IsAV X G) {g : ℕ} (hg : 1 ≤ g) (hdim : topologicalKrullDim X.left = g)
    (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F) (y : X.left) :
    letI := G X
    Set.encard (Set.univ : Set (base K ⟶ X)) =
      (((1:ℕ) • (𝟙 X : X ⟶ X) - F).left.finrank y : ENat) := by
  let _ := G X
  let _ := G (testObj K)
  let d := (1:ℕ) • (𝟙 X : X ⟶ X) - F
  have he : IsFinite d.left ∧ Etale d.left :=
    Conjectures.Erdos.MerelFrobeniusEtale K g hg X G hX hdim F hF 1 (Nat.coprime_one_left _)
  have hs : {x : testObj K ⟶ X | x ≫ F = x} = {x : testObj K ⟶ X | x ≫ d = 0} := by
    ext x
    let L : (X ⟶ X) →+ (testObj K ⟶ X) :=
      AddMonoidHom.mk' (fun f => x ≫ f) (hX.2.2.2 _ _ x)
    change x ≫ F = x ↔ L ((1:ℕ) • (𝟙 X : X ⟶ X) - F) = 0
    rw [one_smul, map_sub, sub_eq_zero]
    change x ≫ F = x ↔ x ≫ 𝟙 X = x ≫ F
    rw [Category.comp_id, eq_comm]
  rw [fixed F hF, hs]
  exact pointRank hX.2.2.1 d he y 0

end Mw
