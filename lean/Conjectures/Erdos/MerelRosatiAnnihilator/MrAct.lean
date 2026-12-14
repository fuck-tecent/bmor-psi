import Conjectures.Erdos.MerelRosatiAnnihilator.MrKernel
import Conjectures.Erdos.MerelRosatiAnnihilator.MrFactor
import Conjectures.Erdos.MerelFrobeniusDegree

open CategoryTheory AlgebraicGeometry
open MerelFD

namespace MrBridge

noncomputable section

variable {K : Type} [Field K] {X : Over (Spec (.of K))}
  (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))
  (hX : IsAV X G)

def pre {Y : Over (Spec (.of K))} (x : Y ⟶ X) :
    letI := G X
    letI := G Y
    (X ⟶ X) →+ (Y ⟶ X) := by
  let _ := G X
  let _ := G Y
  exact AddMonoidHom.mk' (fun a => x ≫ a) (hX.2.2.2 Y X x)

theorem zero_rule (F : X ⟶ X) (hc : ∀ f : X ⟶ X, F ≫ f = f ≫ F) :
    letI := G X
    ∀ f, pre G hX (0 : X ⟶ X) (pre G hX F f) = pre G hX (0 : X ⟶ X) f := by
  let _ := G X
  intro f
  change (0 : X ⟶ X) ≫ F ≫ f = (0 : X ⟶ X) ≫ f
  have hh : F ≫ (0 : X ⟶ X) = 0 := (pre G hX F).map_zero
  rw [← Category.assoc, ← hc, hh]

theorem pre_injective (d : X ⟶ X) [Flat d.left] [Surjective d.left] :
    Function.Injective (pre G hX d) := by
  have _ : Epi d.left := Flat.epi_of_flat_of_surjective _
  intro x y h
  apply Over.OverMorphism.ext
  apply (cancel_epi d.left).mp
  exact congrArg (fun u : X ⟶ X => u.left) h

include hX in
theorem difference (n : ℕ) (F : X ⟶ X) {Y : Over (Spec (.of K))} (x : Y ⟶ X) :
    letI := G X
    letI := G Y
    x ≫ (n • (𝟙 X : X ⟶ X) - F) = n • x - x ≫ F := by
  let _ := G X
  let _ := G Y
  change pre G hX x _ = _
  rw [map_sub, map_nsmul]
  change n • (x ≫ 𝟙 X) - x ≫ F = _
  rw [Category.comp_id]

theorem apply_orbit (F : X ⟶ X) (hc : ∀ f : X ⟶ X, F ≫ f = f ≫ F)
    (P : Polynomial ℤ) {Y : Over (Spec (.of K))} (x : Y ⟶ X) :
    letI := G X
    letI := G Y
    x ≫ orbit (pre G hX F) (𝟙 X) P =
      ∑ i ∈ P.support, P.coeff i • ((fun z : Y ⟶ X => z ≫ F)^[i] x) := by
  let _ := G X
  let _ := G Y
  have hh (i : ℕ) :
      pre G hX x ((pre G hX F)^[i] (𝟙 X)) = (fun z : Y ⟶ X => z ≫ F)^[i] x := by
    induction i with
    | zero => exact Category.comp_id x
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      change x ≫ F ≫ ((pre G hX F)^[i] (𝟙 X)) = (x ≫ ((pre G hX F)^[i] (𝟙 X))) ≫ F
      rw [hc, Category.assoc]
  change pre G hX x (orbit _ _ _) = _
  simp only [orbit, map_sum, map_zsmul, hh]

end
end MrBridge
