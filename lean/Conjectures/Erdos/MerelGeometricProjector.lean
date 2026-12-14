import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.MPG7
import Conjectures.Erdos.MerelGeometricProjector.MPG2

open CategoryTheory AlgebraicGeometry MGPAuxMerelProjNorm MGPAuxMerelDifferential MGPAuxMerelDifferential.BC MGPAuxMerelFamily

set_option maxHeartbeats 3000000 in
theorem Conjectures.Erdos.MerelGeometricProjector : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K] (g : ℕ), 1 ≤ g →
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let pt : O := CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id S)
    let AV := fun (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)) =>
      AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.Smooth X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧
      ∀ (Y Z : O) (f : H Y Z) (u v : H Z X), m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)), AV X G →
    topologicalKrullDim X.left = g →
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    letI : AddCommGroup (H q X) := G q
    let sub := ∃ (h : ℕ), 1 ≤ h ∧ h < g ∧
      ∃ (Y : O) (p : H Y q) (i : H Y X),
        AlgebraicGeometry.IsProper p.left ∧ AlgebraicGeometry.Smooth p.left ∧
        AlgebraicGeometry.GeometricallyConnected p.left ∧ topologicalKrullDim Y.left = h ∧
        (∀ T : O, Function.Injective (fun y : H T Y => (m y p, m y i))) ∧
        ∀ (T : O) (t : H T q),
          letI := G T
          ∃ D : AddSubgroup (H T X), ∀ x, (x ∈ D ↔ ∃ y : H T Y, m y p = t ∧ m y i = x)
    sub →
    let E := fun (B : O) => ∀ T : O, H T B → H T X → H T X
    let lin := fun (B : O) (f : E B) =>
      (∀ (T U : O) (u : H T U) (p : H U B) (x : H U X),
        m u (f U p x) = f T (m u p) (m u x)) ∧
      ∀ (T : O) (p : H T B) (x y : H T X),
        f T p (@Add.add _ (G T).toAdd x y) =
          @Add.add _ (G T).toAdd (f T p x) (f T p y)
    let P := fun (B : O) (n : ℕ) (f : E B) => lin B f ∧
      (∀ (T : O) (p : H T B) (x : H T X),
        letI := G T
        f T p (f T p x) = n • f T p x) ∧
      (∃ (T : O) (p : H T B) (x : H T X), letI := G T; f T p x ≠ 0) ∧
      (∃ (T : O) (p : H T B) (x : H T X), letI := G T; f T p x ≠ n • x)
    ∃ n : ℕ, 1 ≤ n ∧ ∃ f : E q, P q n f) := by
  classical
  intro K _ _ g _hg S O H m _pt _ X G hX hx q _ hs _ _ _
  let Ω := AlgebraicClosure K
  let κ := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have _ : IsIntegralHom κ := by
    apply (IsIntegralHom.SpecMap_iff).mpr
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have _ : Surjective κ := by
    rw [surjective_iff]
    exact fun _ => ⟨IsLocalRing.closedPoint Ω,Subsingleton.elim _ _⟩
  have _ : IsProper X.hom := hX.1
  have _ : Smooth X.hom := hX.2.1
  have _ : GeometricallyConnected X.hom := hX.2.2.1
  have hG : Pulls G := hX.2.2.2
  obtain ⟨h,hh,hh',Y,p,i,hp,hp',hc,hy,hm,hD⟩ := hs
  let B := viewed p
  let V := base X κ
  let j := inclusion p i
  let A := law X κ G
  have _ : Mono j := monic p i hm
  have _ : IsProper B.hom := hp
  have hno : ¬Surjective j.left :=
    not_onto (B := B) (X := X) κ j hh' hx hy
  obtain ⟨J,hJ,hj⟩ := law_from_family G hG p i hD
  obtain ⟨n,hn,e,he,heq,h₀,h₁⟩ := project (V := V) (B := B) A J
    ⟨inferInstance,inferInstance,inferInstance,pulls κ G hG⟩
    ⟨hp,hp',hc,hJ⟩ j hj hh hy hno
  obtain ⟨T,t,x,h₀',h₁'⟩ := encode_nondeg (q := q) G hG n e h₀ h₁
  exact ⟨n,hn,encode (q := q) e,⟨fun _ _ => encode_natural (q := q) e,
    fun _ => encode_linear (q := q) G hG e he⟩,
    fun _ => encode_square (q := q) G hG n e heq,⟨T,t,x,h₀'⟩,⟨T,t,x,h₁'⟩⟩
