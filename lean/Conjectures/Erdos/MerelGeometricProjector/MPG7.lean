import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.MPG6
import Conjectures.Erdos.MerelGeometricProjector.MPG5
import Conjectures.Erdos.MerelGeometricProjector.MPG3

namespace MGPAuxMerelFamily

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm MGPAuxMerelDifferential MGPAuxMerelDifferential.BC
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {V B : Over (Spec (CommRingCat.of k))}

lemma project (G : GroupLaw V) (J : GroupLaw B)
    (hX : IsProper V.hom ∧ Smooth V.hom ∧ GeometricallyConnected V.hom ∧ Pulls G)
    (hY : IsProper B.hom ∧ Smooth B.hom ∧ GeometricallyConnected B.hom ∧ Pulls J)
    (j : B ⟶ V) [Mono j] (hj : Linear J G j)
    {h : ℕ} (hh : 1 ≤ h) (hd : topologicalKrullDim B.left = h)
    (hj' : ¬ Surjective j.left) :
    let _ := G V
    ∃ n : ℕ, 1 ≤ n ∧ ∃ e : V ⟶ V, Linear G G e ∧ e ≫ e = n • e ∧
      e ≠ 0 ∧ e ≠ n • 𝟙 V := by
  let _ : ∀ T, AddCommGroup (T ⟶ V) := G
  let _ : ∀ T, AddCommGroup (T ⟶ B) := J
  have _ := hX.1
  have _ := hX.2.1
  have _ := hX.2.2.1
  have _ := hY.1
  have _ := hY.2.1
  have _ := hY.2.2.1
  obtain ⟨n,hn,r,hr,hjr⟩ := retract G J hX hY j hj
  have h : (j ≫ r) ≫ j = n • j := by
    rw [hjr,post_n hj,Category.id_comp]
  let e := r ≫ j
  refine ⟨n,hn,e,?_,?_,?_,?_⟩
  · intro T x y
    change (x+y) ≫ r ≫ j = x ≫ r ≫ j + y ≫ r ≫ j
    rw [← Category.assoc,post_add hr,post_add hj,Category.assoc,Category.assoc]
  · unfold e
    rw [Category.assoc,← Category.assoc j,h]
    exact map_nsmul (pull G hX.2.2.2 r) n j
  · intro he
    apply nonzero_n J hY.2.2.2 n hn hh hd
    apply (cancel_mono j).mp
    rw [← hjr,Category.assoc]
    change j ≫ e = _
    rw [he,pre_zero G hX.2.2.2,post_zero hj]
  · intro he
    have hu : Surjective e.left := by rw [he]; exact surj_n G hX.2.2.2 n hn
    apply hj'
    rw [surjective_iff]
    intro x
    obtain ⟨y,rfl⟩ := ((surjective_iff _).mp hu) x
    exact ⟨r.left y,rfl⟩

omit [CharZero k] [IsAlgClosed k] in
lemma not_onto {S : Scheme.{0}} {X : Over S} [IsProper X.hom]
    (v : Spec (CommRingCat.of k) ⟶ S) [IsIntegralHom v] [Surjective v]
    (j : B ⟶ base X v) [IsProper B.hom] {g h : ℕ} (hh : h < g)
    (hx : topologicalKrullDim X.left = g) (hy : topologicalKrullDim B.left = h) :
    ¬Surjective j.left := by
  intro hj
  have _ : IsProper (j.left ≫ (base X v).hom) := by rw [Over.w]; infer_instance
  have _ : IsProper j.left := IsProper.of_comp j.left (base X v).hom
  let π := pullback.fst X.hom v
  have _ : IsIntegralHom π :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) (IsPullback.of_hasPullback X.hom v).flip
      ‹IsIntegralHom v›
  have _ : Surjective π := by unfold π; infer_instance
  have hh' := dim_down (j.left ≫ π) hy
  rw [hx] at hh'
  exact hh.not_ge (by exact_mod_cast hh')

end
end MGPAuxMerelFamily
