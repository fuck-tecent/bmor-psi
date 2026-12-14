import Mathlib
import Conjectures.Erdos.MerelEndomorphismInvariance.Displacement
import Conjectures.Erdos.MerelEndomorphismInvariance.Dense

namespace EIDLocalCompact

open CategoryTheory AlgebraicGeometry Filter

noncomputable section

variable {K : CommRingCat.{0}} {q : Over (Spec K)}
    (κ : K ⟶ C) (X : Over (Spec K)) [IsProper X.hom]
    (f : ∀ T : Over (Spec K), (T ⟶ q) → (T ⟶ X) → (T ⟶ X))
    (hf : ∀ (T U : Over (Spec K)) (u : T ⟶ U) (a : U ⟶ q) (z : U ⟶ X),
        u ≫ f U a z = f T (u ≫ a) (u ≫ z))

include hf in
lemma lim_natural {I : Type} (U : Ultrafilter I) (p : test κ ⟶ q) (x : I → Pt κ X) :
    limPt U κ X (fun i => f _ p (x i)) = f _ p (limPt U κ X x) := by
  classical
  let a := link κ (κ ≫ diag I) (diag I) rfl
  let b := link κ (κ ≫ embed U) (embed U) rfl
  have h : fromIntegral U κ ≫ b = generic U κ ≫ a := by
    apply Over.OverMorphism.ext
    change Spec.map (inclusion U) ≫ Spec.map (embed U) = Spec.map (quot U) ≫ Spec.map (diag I)
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))
  have hr : realize U κ X (fun i => f _ p (x i)) =
      f _ (b ≫ p) (realize U κ X x) := by
    obtain ⟨y,hy,he⟩ := realize_spec U κ X x
    apply realize_unique U κ X _ _ (f _ (a ≫ p) y)
    · rw [hf,hf,← Category.assoc (fromIntegral U κ) b p,h,Category.assoc,hy]
    · apply he.mono
      intro i hi
      have hobs : obs κ i ≫ a = 𝟙 (test κ) := by
        apply Over.OverMorphism.ext
        change Spec.map (ev i) ≫ Spec.map (diag I) = 𝟙 _
        rw [← Spec.map_comp, show diag I ≫ ev i = 𝟙 _ from
          CommRingCat.hom_ext (RingHom.ext fun _ => rfl),Spec.map_id]
      rw [hf,← Category.assoc,hobs,Category.id_comp,hi]
  have hres : residue U κ ≫ b = 𝟙 (test κ) := by
    apply Over.OverMorphism.ext
    change Spec.map (standard U) ≫ Spec.map (embed U) = 𝟙 _
    rw [← Spec.map_comp, show embed U ≫ standard U = 𝟙 _ from
      CommRingCat.hom_ext (RingHom.ext fun z => std_const U z),Spec.map_id]
  rw [limPt,limPt,hr,hf,← Category.assoc,hres,Category.id_comp]

variable (G : ∀ Y : Over (Spec K), AddCommGroup (Y ⟶ X))
    (hG : ∀ (Y Z : Over (Spec K)) (u : Y ⟶ Z) (v w : Z ⟶ X),
      u ≫ (@Add.add _ (G Z).toAdd v w) =
      @Add.add _ (G Y).toAdd (u ≫ v) (u ≫ w))

include hf hG in
set_option maxHeartbeats 2200000 in
lemma kill_dense (p : test κ ⟶ q)
    (hl : let _ := G (test κ)
          ∀ x y : Pt κ X, f _ p (x+y) = f _ p x + f _ p y)
    (hs : let _ := G (test κ)
          ∀ n : ℕ, 1 ≤ n → Function.Surjective (fun x : Pt κ X => n • x))
    (ht : let _ := G (test κ)
          ∀ m : ℕ, ∀ x : Pt κ X, (3^m : ℕ) • x = 0 → f _ p x = 0)
    (z : Pt κ X) : let _ := G (test κ); f _ p z = 0 := by
  classical
  let _ : AddCommGroup (Pt κ X) := G (test κ)
  let F : Pt κ X →+ Pt κ X := AddMonoidHom.mk' (f _ p) hl
  let D := X.left.affineOpenCover
  let t : Spec C := Classical.arbitrary _
  let y := (0 : Pt κ X).left t
  let j : Spec (D.X (D.idx y)) ⟶ X.left := D.f (D.idx y)
  have hr : Set.range (0 : Pt κ X).left ⊆ Set.range j := by
    rintro _ ⟨u,rfl⟩
    have uniq : ∀ a b : Spec C, a = b := fun _ _ => Subsingleton.elim _ _
    rw [uniq u t]
    exact D.covers y
  obtain ⟨e,he⟩ := liftToAffine j (0 : Pt κ X).left hr
  obtain ⟨E,hE⟩ := spanning X j
  change F z = 0
  refine EIDLocalSeparated.extinguish (fun t => {x | Near κ X j E e t x})
    (near_mono κ X j E e) (fun _ ht' => near_cover κ X j E G hG 0 e he ht')
    (sub_control κ X G hG j hE e he) hs ?_ F ht ?_ z
  · obtain ⟨r,hp,hb⟩ := ker_expand κ X G hG j hE e he 3
      (by decide) (1/2) (by norm_num) (by norm_num)
    exact ⟨r,((3 : ℕ) : ℝ)-1/2,hp,by norm_num,fun s h h' v => (hb s h h' v).2⟩
  · intro w hw
    have hclose : ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r → ∀ x : Pt κ X,
        (Near κ X j E e s x ∧ F x = w) → False := by
      apply at_small_exact (fun s x => Near κ X j E e s x ∧ F x = w) (fun _ _ => False)
      intro U r h x hx
      have hz : limPt U κ X x = 0 :=
        (vanishes h κ X G hG j hE e he x (fun i => (hx i).1)).2
      have heq : (fun i => f _ p (x i)) = fun _ => w := funext fun i => (hx i).2
      have hh := lim_natural κ X f hf U p x
      rw [heq,lim_const,hz] at hh
      exact (hw (hh.trans (map_zero F))).elim
    obtain ⟨r,hp,hc⟩ := hclose
    exact ⟨r,hp,fun x hv h => hc r hp le_rfl x ⟨hv,h⟩⟩

end
end EIDLocalCompact
