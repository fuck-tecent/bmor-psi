import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T0
import Conjectures.Erdos.MerelGeometricProjector.T2
import Conjectures.Erdos.MerelGeometricProjector.T4

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

variable {k L K : Type} [Field k] [Field L] [Field K]
    {X Y : Over (Spec (CommRingCat.of k))}
    {κ : CommRingCat.of k ⟶ CommRingCat.of K} {δ : CommRingCat.of k ⟶ CommRingCat.of L}
    [IsIntegral (Fiber Y δ).left]

lemma joint_generic (G : GroupLaw X) (hG : Pulls G) (i : Y ⟶ X) [Mono i]
    (ζ : aff δ ⟶ X) (x : aff κ ⟶ X)
    {v : CommRingCat.of L ⟶ (Fiber Y δ).left.functionField}
    {p : aff (δ ≫ v) ⟶ Fiber Y δ} (hp : Generic p)
    (hs : p ≫ stem Y δ = sc v (u := δ) rfl)
    (a : CommRingCat.of K ⟶ (Fiber Y δ).left.functionField)
    (ha : κ ≫ a = δ ≫ v)
    (he : let _ := G (aff (δ ≫ v))
      sc a ha ≫ x = sc v (u := δ) rfl ≫ ζ + p ≫ coord Y δ ≫ i) :
    Together (K := K) (E := (Fiber Y δ).left.functionField) (D₀ := L) a v := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  intro A f g h₁ h₂
  let u := δ ≫ v
  have hu : u ≫ g = u ≫ f := by unfold u; rw [Category.assoc,Category.assoc,h₂]
  let b := sc f (u := u) rfl
  let c := sc g hu
  have h₃ : b ≫ sc v (u := δ) rfl = c ≫ sc v (u := δ) rfl :=
    Over.OverMorphism.ext (by
      change Spec.map f ≫ Spec.map v = Spec.map g ≫ Spec.map v
      rw [← Spec.map_comp,← Spec.map_comp,h₂])
  have h₄ : b ≫ sc a ha = c ≫ sc a ha :=
    Over.OverMorphism.ext (by
      change Spec.map f ≫ Spec.map a = Spec.map g ≫ Spec.map a
      rw [← Spec.map_comp,← Spec.map_comp,h₁])
  have h₅ : b ≫ sc a ha ≫ x = c ≫ sc a ha ≫ x := by
    rw [← Category.assoc b,h₄,Category.assoc c]
  rw [he,pre_add G hG,pre_add G hG,← Category.assoc b _ ζ,
    ← Category.assoc c _ ζ,h₃] at h₅
  have h₆ : b ≫ p = c ≫ p := by
    apply fiber_ext
    · rw [← cancel_mono i]
      simpa only [Category.assoc] using add_left_cancel h₅
    · rw [Category.assoc b,Category.assoc c,hs,h₃]
  have h₇ : Spec.map f ≫ p.left = Spec.map g ≫ p.left := congrArg (fun e => e.left) h₆
  unfold Generic at hp
  rw [hp] at h₇
  exact Spec.map_inj.mp ((cancel_mono _).mp h₇)

variable [IsIntegral X.left]

lemma meets_generic (G : GroupLaw X) (hG : Pulls G) (i : Y ⟶ X)
    (ζ : aff δ ⟶ X)
    {u : CommRingCat.of k ⟶ CommRingCat.of K}
    (x : aff u ⟶ X) (y : aff u ⟶ Y)
    (hx : center x = genericPoint X.left)
    (j : aff u ⟶ aff δ)
    (hj : let _ := G (aff u); j ≫ ζ = x - y ≫ i) :
    let _ := G (Fiber Y δ)
    (stem Y δ ≫ ζ + coord Y δ ≫ i).left (genericPoint (Fiber Y δ).left) =
      genericPoint X.left := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let q := stem Y δ ≫ ζ + coord Y δ ≫ i
  have h : pair j y ≫ q = x := by
    unfold q
    rw [pre_add G hG,← Category.assoc,← Category.assoc,stem_pair,coord_pair,hj,sub_add_cancel]
  apply generic_image q.left (t := center (pair j y))
  change center (pair j y ≫ q) = genericPoint X.left
  rw [h,hx]

end
end MGPAuxMerelDifferential.Trace
