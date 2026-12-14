import Conjectures.Erdos.MerelRosatiAnnihilator.MrAct
import Conjectures.Erdos.MerelRosatiAnnihilator.MrDesc

open CategoryTheory AlgebraicGeometry
open MerelFD

namespace MrBridge

noncomputable section

variable {K : Type} [Field K] {X : Over (Spec (.of K))}
  (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))
  (hX : IsAV X G)


theorem divide (F : X ⟶ X)
    (hc : ∀ f : X ⟶ X, F ≫ f = f ≫ F)
    (P : Polynomial ℤ) (n : ℕ) :
    letI := G X
    let d := n • (𝟙 X : X ⟶ X) - F
    IsFinite d.left → Etale d.left → Surjective d.left →
    (∃ u, d ≫ u = orbit (pre G hX F) (𝟙 X) P) →
    ∃ u, (0 : X ⟶ X) ≫ u = 0 ∧
      n • u - (pre G hX F) u = orbit (pre G hX F) (𝟙 X) P := by
  let _ := G X
  intro d hd het hs he
  have hf0 : (0 : X ⟶ X) ≫ F = 0 := (hc 0).symm.trans (pre G hX F).map_zero
  have hd0 : (0 : X ⟶ X) ≫ d = 0 := by
    dsimp [d]
    rw [difference G hX, hf0, smul_zero, sub_zero]
  apply factor (pre G hX (0 : X ⟶ X)) (pre G hX F) (𝟙 X) P
    (zero_rule G hX F hc) (Category.comp_id (0 : X ⟶ X)) n
    (pre G hX d) (pre_injective G hX d) _ _ _ he
  · intro x
    change (0 : X ⟶ X) ≫ d ≫ x = (0 : X ⟶ X) ≫ x
    rw [← Category.assoc, hd0]
  · intro x
    change d ≫ F ≫ x = F ≫ d ≫ x
    rw [← Category.assoc, ← hc, Category.assoc]
  · change d ≫ 𝟙 X = n • (𝟙 X : X ⟶ X) - F ≫ 𝟙 X
    rw [Category.comp_id, Category.comp_id]

theorem fibers (F : X ⟶ X) (hc : ∀ f : X ⟶ X, F ≫ f = f ≫ F)
    (P : Polynomial ℤ) (n r : ℕ) (he : P.eval (n:ℤ) = r) :
    letI := G X
    letI := G (testObj K)
    let d := n • (𝟙 X : X ⟶ X) - F
    ∀ T : (testObj K ⟶ X) →+ (testObj K ⟶ X),
      (∀ x : testObj K ⟶ X, x ≫ F = T x) →
      Set.encard {x : testObj K ⟶ X | x ≫ d = 0} = (r : ENat) →
      ∀ x y : testObj K ⟶ X, x ≫ d = y ≫ d →
        x ≫ orbit (pre G hX F) (𝟙 X) P = y ≫ orbit (pre G hX F) (𝟙 X) P := by
  let _ := G X
  let _ := G (testObj K)
  intro d T ht hr x y hxy
  have hδ (x : testObj K ⟶ X) : x ≫ d = n • x - T x :=
    (difference G hX n F x).trans (by rw [ht])
  simp only [hδ] at hr hxy
  rw [apply_orbit G hX F hc, apply_orbit G hX F hc, funext ht]
  exact fiber_const T P n r hr he hxy

end
end MrBridge
