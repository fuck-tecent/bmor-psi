import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion
import Conjectures.Erdos.MerelSimpleFactors

/- The diagram and dimension arguments below are adapted from
   MerelProjectorTorsion/Projector.lean and Finish.lean by andyblocker
   and goldbach-proofs contributors (f0ca1c6e5, Apache License 2.0).
   Keep the specified embedding throughout, and retain the quotient
   morphism and its kernel on all test schemes. -/

open CategoryTheory AlgebraicGeometry MerelProjNorm

namespace Msq

section
variable {S : Scheme.{0}} {X Y Z : Over S}

set_option maxHeartbeats 1200000 in
lemma keeping_embedding (n : ℕ) (G : GroupLaw X) (H : GroupLaw Y) (D : GroupLaw Z)
    (g : Pulls G) (h : Pulls H) (d : Pulls D)
    (i : Y ⟶ X) (j : Z ⟶ X) (s : X ⟶ Y) (r : X ⟶ Z)
    (hi : Linear H G i) (hj : Linear D G j) (hs : Linear G H s) (hr : Linear G D r)
    [IsSeparated X.hom] [AlgebraicGeometry.IsReduced Y.left] [AlgebraicGeometry.IsReduced Z.left]
    [Surjective s.left] [Surjective r.left]
    (ci : IsClosedImmersion i.left) (cj : IsClosedImmersion j.left)
    (f p : X ⟶ X) (hf : s ≫ i = f) (hp : r ≫ j = p) :
    let _ := G X
    p = n • 𝟙 X - f → p ≫ p = n • p → f ≫ p = 0 →
    ∃ P : Diagram X Y Z n, P.G = G ∧ P.H = H ∧ P.D = D ∧ P.i = i ∧ Surjective P.r.left := by
  let _ : ∀ T : Over S, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T : Over S, AddCommGroup (T ⟶ Z) := D
  intro _ hpf hpp hfp
  have : Mono j := Over.mono_of_mono_left j
  have hzero : i ≫ p = 0 := by
    apply by_surj s
    rw [← Category.assoc,hf,hfp,pre_zero G g]
  have hn : j ≫ p = n • j := by
    apply by_surj r
    rw [← Category.assoc,hp,hpp]
    exact (map_nsmul (pull G g r) n j |>.trans (congrArg (fun z => n • z) hp)).symm
  refine ⟨⟨G,H,D,g,h,d,i,j,s,r,hi,hj,hs,hr,ci,cj,?_,?_,?_⟩,rfl,rfl,rfl,rfl,‹Surjective r.left›⟩
  · intro T y
    apply (cancel_mono j).mp
    rw [Category.assoc,hp,Category.assoc,hzero,pre_zero G g,post_zero hj]
  · intro T z
    apply (cancel_mono j).mp
    rw [Category.assoc,hp,Category.assoc,hn,post_n hj]
    exact map_nsmul (pull G g z) n j
  · intro T x
    rw [hf,hp,hpf,pre_sub G g,pre_n G g]
    abel

end

variable {k : Type} [Field k] [NumberField k]
variable {X Y Z : Over (Spec (CommRingCat.of k))} {n : ℕ}

set_option maxHeartbeats 3000000 in
lemma quotient_of_diagram (P : Diagram X Y Z n) [Surjective P.r.left] (hn : 1 ≤ n)
    (hX : Good X P.G) (hY : Good Y P.H) (hZ : Good Z P.D)
    {g b c : ℕ} (hg : 1 ≤ g) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hx : topologicalKrullDim X.left = g) (hy : topologicalKrullDim Y.left = b)
    (hz : topologicalKrullDim Z.left = c) :
    ∃ (W : Over (Spec (CommRingCat.of k))) (D : GroupLaw W), Good W D ∧
      topologicalKrullDim W.left = (g-b : ℕ) ∧
      ∃ q : X ⟶ W, Linear P.G D q ∧ Surjective q.left ∧
        ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ X),
          let _ := D T
          x ≫ q = 0 ↔ ∃ y : T ⟶ Y, y ≫ P.i = x := by
  have _ : IsProper X.hom := hX.1
  have _ : IsProper Y.hom := hY.1
  have _ : IsProper Z.hom := hZ.1
  have _ : Smooth X.hom := hX.2.1
  have _ : Smooth Y.hom := hY.2.1
  have _ : Smooth Z.hom := hZ.2.1
  have _ : GeometricallyConnected X.hom := hX.2.2.1
  have _ : GeometricallyConnected Y.hom := hY.2.2.1
  have _ : GeometricallyConnected Z.hom := hZ.2.2.1
  have _ : IsProper P.r.left := over_proper P.r
  have _ : IsClosedImmersion P.i.left := P.ci
  have _ : Mono P.i := Over.mono_of_mono_left P.i
  have mX : IsFinite P.mX.left ∧ Etale P.mX.left ∧ Surjective P.mX.left :=
    multiplication hX hg hx hn
  have mZ : IsFinite P.mZ.left ∧ Etale P.mZ.left ∧ Surjective P.mZ.left :=
    multiplication hZ hc hz hn
  have _ : IsFinite P.mX.left := mX.1
  have _ : Etale P.mX.left := mX.2.1
  have _ : Surjective P.mX.left := mX.2.2
  have _ : IsFinite P.mZ.left := mZ.1
  have _ : Etale P.mZ.left := mZ.2.1
  have _ : Surjective P.mZ.left := mZ.2.2
  have _ : Etale P.mY.left := (multiplication hY hb hy hn).2.1
  obtain ⟨D,hW,hq,hqs,hql,hd,hk⟩ := P.quotient
  have hw : topologicalKrullDim P.W.left = c := hd.trans hz
  obtain ⟨he,_⟩ := measure hX hY hW hg hb hc hx hy hw P.i P.hi P.q hq hk
  refine ⟨P.W,D,hW,?_,P.q,hq,hqs,hk⟩
  rw [show g-b = c by omega]
  exact hw

end Msq

set_option maxHeartbeats 3200000 in
theorem Conjectures.Erdos.MerelSubvarietyQuotient : (by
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
    let lin := fun {U V : O} (A : ∀ T : O, AddCommGroup (H T U))
        (B : ∀ T : O, AddCommGroup (H T V)) (h : H U V) =>
      ∀ (T : O) (x y : H T U), m (@Add.add _ (A T).toAdd x y) h =
        @Add.add _ (B T).toAdd (m x h) (m y h)
    ∀ (b : ℕ), 1 ≤ b → b < g →
    ∀ (Y : O) (J : ∀ T : O, AddCommGroup (H T Y)), AV Y J →
    topologicalKrullDim Y.left = b →
    ∀ i : H Y X, AlgebraicGeometry.IsClosedImmersion i.left → lin J G i →
    ∃ (Z : O) (D : ∀ T : O, AddCommGroup (H T Z)), AV Z D ∧
      topologicalKrullDim Z.left = (g-b : ℕ) ∧
      ∃ q : H X Z, lin G D q ∧ AlgebraicGeometry.Surjective q.left ∧
        ∀ (T : O) (x : H T X), letI : AddCommGroup (H T Z) := D T
                               (m x q = 0 ↔ ∃ y : H T Y, m y i = x)) := by
  classical
  intro K _ _ g hg S O H m pt AV X G hX hx lin b hb hbg Y J hY hy i hci hi
  have _ : IsProper X.hom := hX.1
  have _ : Smooth X.hom := hX.2.1
  have _ : GeometricallyConnected X.hom := hX.2.2.1
  have _ : IsProper Y.hom := hY.1
  have _ : Smooth Y.hom := hY.2.1
  have _ : GeometricallyConnected Y.hom := hY.2.2.1
  have _ : Mono i := Over.mono_of_mono_left i
  let _ : AddCommGroup (H X X) := G X
  let _ : AddCommGroup (H Y Y) := J Y
  -- Construct a rational projector whose image is this particular Y.
  obtain ⟨n,hn,s,hs,his⟩ := Mgp.retract G J hX.2.2.2 hY.2.2.2 i hi
  have hss : Surjective s.left := by
    have hs' : Surjective (i ≫ s).left := by
      rw [his]
      exact Mgp.mul_surj J hY.2.2.2 n hn
    rw [surjective_iff]
    intro y
    obtain ⟨z,rfl⟩ := ((surjective_iff _).mp hs') y
    exact ⟨i.left z,rfl⟩
  have hd : 0 < topologicalKrullDim Y.left := by rw [hy]; exact_mod_cast hb
  have hl : topologicalKrullDim Y.left < topologicalKrullDim X.left := by
    rw [hy,hx]
    exact_mod_cast hbg
  obtain ⟨h0,hm⟩ := Mgp.genuine G J hX.2.2.2 hY.2.2.2 hd hl i hci n hn s his
  let f : H X X := s ≫ i
  have hf : Linear G G f := Mgp.composite G J i s hi hs
  have he : f ≫ f = n • f := by
    simpa only [Category.id_comp] using Mgp.scaled G J i s hY.2.2.2 hi n his X (𝟙 X)
  -- Normalize the projection onto the complementary image.
  let p : H X X := n • (𝟙 X : H X X) - f
  obtain ⟨hf',he',h0',hm',hp⟩ := complement G hX.2.2.2 n f hf he h0 hm
  obtain ⟨c,hc,_,Z,D,hZ,hz,j,hcj,hj,r,hr,hrs,hrj⟩ :=
    Conjectures.Erdos.MerelProjectorImage K g hg X G hX hx n hn p hf' he' h0' hm'
  have _ : Smooth Z.hom := hZ.2.1
  have _ : AlgebraicGeometry.IsReduced Y.left := MPTLocalGeometry.reduced_scheme Y.hom
  have _ : AlgebraicGeometry.IsReduced Z.left := MPTLocalGeometry.reduced_scheme Z.hom
  obtain ⟨P,pG,pJ,pD,pi,pr⟩ := Msq.keeping_embedding n G J D hX.2.2.2 hY.2.2.2 hZ.2.2.2
    i j s r hi hj hs hr hci hcj f p rfl hrj rfl he' hp
  have goodX : Good X P.G := by rw [pG]; exact hX
  have goodY : Good Y P.H := by rw [pJ]; exact hY
  have goodZ : Good Z P.D := by rw [pD]; exact hZ
  obtain ⟨W,L,hW,hw,q,hq,hqs,hk⟩ :=
    Msq.quotient_of_diagram P hn goodX goodY goodZ hg hb hc hx hy hz
  rw [pG] at hq
  rw [pi] at hk
  exact ⟨W,L,hW,hw,q,hq,hqs,hk⟩
