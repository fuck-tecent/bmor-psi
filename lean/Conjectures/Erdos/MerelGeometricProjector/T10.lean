import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T6
import Conjectures.Erdos.MerelGeometricProjector.T8
import Conjectures.Erdos.MerelGeometricProjector.T9

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

variable {k K L E Ω B : Type} [Field k] [Field K] [Field L] [Field E] [Field Ω] [Field B]
    {X Y : Over (Spec (CommRingCat.of k))}
    {κ : CommRingCat.of k ⟶ CommRingCat.of K}
    {δ : CommRingCat.of k ⟶ CommRingCat.of L}
    {a : CommRingCat.of K ⟶ CommRingCat.of E}
    {s : CommRingCat.of K ⟶ CommRingCat.of Ω}
    {w : CommRingCat.of Ω ⟶ CommRingCat.of B}
    {G : GroupLaw X} {H : GroupLaw Y} {i : Y ⟶ X} {x : aff κ ⟶ X}
    [IsIntegral (Fiber Y δ).left]

lemma Frame.shift (F : Frame G i x δ a) (hG : Pulls G) (hi : Linear H G i)
    (σ : Emb a s) (t : aff ((κ ≫ s) ≫ w) ⟶ Y)
    (ρ : CommRingCat.of E ⟶ CommRingCat.of B) (hρ : (δ ≫ F.v) ≫ ρ = (κ ≫ s) ≫ w)
    (hv : F.v ≫ ρ = (F.v ≫ σ.val) ≫ w)
    (ht : let _ := H (aff ((κ ≫ s) ≫ w))
      sc ρ hρ ≫ F.y = t + sc w (u := κ ≫ s) rfl ≫ conjugate F.ha F.y σ) :
    let _ := G (aff ((κ ≫ s) ≫ w))
    sc (a ≫ ρ) (u := κ) (v := (κ ≫ s) ≫ w) (by rw [← Category.assoc,F.ha,hρ]) ≫ x =
      (sc (s ≫ w) (u := κ) (v := (κ ≫ s) ≫ w) (by rw [Category.assoc]) ≫ x) + t ≫ i := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let l := sc ρ hρ
  let r := sc w (u := κ ≫ s) rfl ≫
    sc σ.val (u := δ ≫ F.v) (v := κ ≫ s) (by rw [← F.ha,Category.assoc,σ.property])
  have h₁ : l ≫ sc a F.ha = sc (a ≫ ρ) (u := κ) (v := (κ ≫ s) ≫ w) (by rw [← Category.assoc,F.ha,hρ]) :=
    sc_comp .. 
  have h₂ : r ≫ sc a F.ha = sc (s ≫ w) (u := κ) (v := (κ ≫ s) ≫ w)
      (by rw [Category.assoc]) := by
    apply Over.OverMorphism.ext
    change (Spec.map w ≫ Spec.map σ.val) ≫ Spec.map a = Spec.map (s ≫ w)
    rw [Category.assoc,← Spec.map_comp,σ.property,Spec.map_comp]
  have h₃ : l ≫ sc F.v (u := δ) rfl = r ≫ sc F.v (u := δ) rfl := by
    apply Over.OverMorphism.ext
    change Spec.map ρ ≫ Spec.map F.v = (Spec.map w ≫ Spec.map σ.val) ≫ Spec.map F.v
    rw [← Spec.map_comp,hv,Spec.map_comp,Spec.map_comp,Category.assoc]
  have h₄ : l ≫ F.y = t + r ≫ F.y := by
    unfold r
    rw [Category.assoc (sc w (u := κ ≫ s) rfl)]
    exact ht
  dsimp only
  rw [← h₁,← h₂,Category.assoc l,Category.assoc r,F.eq,pre_add G hG,pre_add G hG,
    ← Category.assoc l _ F.ζ,← Category.assoc r _ F.ζ,h₃,
    ← Category.assoc l F.y,← Category.assoc r F.y,h₄,post_add hi]
  abel

lemma Frame.moves (F : Frame G i x δ a) (H : GroupLaw Y) (hH : Pulls H)
    [IsIntegral (Fiber Y (κ ≫ s)).left]
    (p : aff ((κ ≫ s) ≫ w) ⟶ Fiber Y (κ ≫ s))
    (hp : center p = genericPoint (Fiber Y (κ ≫ s)).left)
    (he : p ≫ stem Y (κ ≫ s) = sc w (u := κ ≫ s) rfl)
    (σ : Emb a s) :
    let _ := H (aff ((κ ≫ s) ≫ w))
    ∃ (ρ : CommRingCat.of E ⟶ CommRingCat.of B) (hρ : (δ ≫ F.v) ≫ ρ = (κ ≫ s) ≫ w),
      F.v ≫ ρ = (F.v ≫ σ.val) ≫ w ∧
      sc ρ hρ ≫ F.y = p ≫ coord Y (κ ≫ s) + sc w (u := κ ≫ s) rfl ≫ conjugate F.ha F.y σ := by
  have h : δ ≫ F.v ≫ σ.val = κ ≫ s := by rw [← Category.assoc,← F.ha,Category.assoc,σ.property]
  exact F.lift _ _ _ (joint_generic_shift H hH p hp he _ h (conjugate F.ha F.y σ))

lemma Frame.inj (F : Frame G i x δ a)
    (ρ : Emb a s → (CommRingCat.of E ⟶ CommRingCat.of B))
    (hv : ∀ σ, F.v ≫ ρ σ = (F.v ≫ σ.val) ≫ w) : Function.Injective ρ := by
  have _ : Mono w := ConcreteCategory.mono_of_injective w w.hom.injective
  intro σ τ h
  apply Subtype.ext
  apply F.joint
  · exact σ.property.trans τ.property.symm
  · rw [← cancel_mono w,← hv,← hv,h]

end
end MGPAuxMerelDifferential.Trace
