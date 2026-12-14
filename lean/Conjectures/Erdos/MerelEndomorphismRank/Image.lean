import Mathlib

namespace MerelTower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

lemma to_dominant {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  constructor
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens => ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩) ?_ ?_
  · change ⨆ U : Y.affineOpens, f.imageι ⁻¹ᵁ U.1 = ⊤
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · intro U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
    rw [← RingHom.injective_iff_ker_eq_bot]
    exact f.toImage_app_injective U

lemma connected_image {S : Scheme.{0}} {X Y : Over S}
    [GeometricallyConnected X.hom] (s : X ⟶ Y) [Surjective s.left] :
    GeometricallyConnected Y.hom := by
  have _ : GeometricallyConnected (s.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun F _ x => ?_⟩
  have hp : ConnectedSpace ↥(pullback (s.left ≫ Y.hom) x) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  rw [← (pullbackRightPullbackFstIso Y.hom x s.left).hom.homeomorph.connectedSpace_iff] at hp
  exact (pullback.snd s.left (pullback.fst Y.hom x)).surjective.connectedSpace
    (pullback.snd s.left (pullback.fst Y.hom x)).continuous

variable {S : Scheme.{0}} {X Y T Z : Over S}

def Factors (i : Y ⟶ X) (f : T ⟶ X) : Prop := ∃ g : T ⟶ Y, g ≫ i = f

lemma Factors.pull {i : Y ⟶ X} {f : T ⟶ X} (h : Factors i f) (g : Z ⟶ T) :
    Factors i (g ≫ f) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨g ≫ t, Category.assoc _ _ _⟩

lemma Factors.of_dom (i : Y ⟶ X) [IsClosedImmersion i.left] (f : T ⟶ X)
    (g : Z ⟶ T) [IsSchemeTheoreticallyDominant g.left]
    (h : Factors i (g ≫ f)) : Factors i f := by
  obtain ⟨t,ht⟩ := h
  have hk := t.left.le_ker_comp i.left
  rw [← Over.comp_left, ht, Over.comp_left, Scheme.Hom.ker_comp,
    g.left.ker_eq_bot, Scheme.IdealSheafData.map_bot] at hk
  let u := IsClosedImmersion.lift i.left f.left hk
  have hu : u ≫ i.left = f.left := IsClosedImmersion.lift_fac _ _ _
  exact ⟨Over.homMk u (by rw [← Over.w i, ← Category.assoc, hu, Over.w]),
    Over.OverMorphism.ext hu⟩

set_option maxHeartbeats 900000 in
lemma Factors.extend (i : Y ⟶ X) [IsClosedImmersion i.left] (s : X ⟶ Y)
    [QuasiCompact s.left] [IsSchemeTheoreticallyDominant s.left] [Flat Z.hom]
    (F : ∀ W : Over S, (W ⟶ Y) → (W ⟶ Z) → (W ⟶ X))
    (nat : ∀ (U W : Over S) (a : U ⟶ W) (x : W ⟶ Y) (z : W ⟶ Z),
      a ≫ F W x z = F U (a ≫ x) (a ≫ z))
    (h : ∀ (W : Over S) (x : W ⟶ X) (z : W ⟶ Z), Factors i (F W (x ≫ s) z))
    (x : T ⟶ Y) (z : T ⟶ Z) : Factors i (F T x z) := by
  let P := Over.mk (pullback.fst Y.hom Z.hom ≫ Y.hom)
  let u : P ⟶ Y := Over.homMk (pullback.fst Y.hom Z.hom) rfl
  let v : P ⟶ Z := Over.homMk (pullback.snd Y.hom Z.hom) pullback.condition.symm
  have _ : Flat u.left := by change Flat (pullback.fst Y.hom Z.hom); infer_instance
  let R := Over.mk (pullback.snd s.left u.left ≫ P.hom)
  let p : R ⟶ P := Over.homMk (pullback.snd s.left u.left) rfl
  let q : R ⟶ X := Over.homMk (pullback.fst s.left u.left) (by
    rw [← Over.w s, ← Category.assoc, pullback.condition, Category.assoc, Over.w]
    rfl)
  have _ : IsSchemeTheoreticallyDominant p.left := by
    change IsSchemeTheoreticallyDominant (pullback.snd s.left u.left)
    infer_instance
  have hp : p ≫ u = q ≫ s := Over.OverMorphism.ext pullback.condition.symm
  have hF : Factors i (F P u v) := by
    apply Factors.of_dom i _ p
    rw [nat,hp]
    exact h _ _ _
  let r : T ⟶ P := Over.homMk
    (pullback.lift x.left z.left ((Over.w x).trans (Over.w z).symm))
    (by
      change _ ≫ pullback.fst Y.hom Z.hom ≫ Y.hom = T.hom
      rw [pullback.lift_fst_assoc,Over.w])
  have hx : r ≫ u = x := Over.OverMorphism.ext (pullback.lift_fst ..)
  have hz : r ≫ v = z := Over.OverMorphism.ext (pullback.lift_snd ..)
  simpa only [nat,hx,hz] using hF.pull r

def NaturalGroup {S : Scheme.{0}} {A : Over S} (G : ∀ T : Over S, AddCommGroup (T ⟶ A)) : Prop :=
  ∀ (T U : Over S) (a : T ⟶ U) (x y : U ⟶ A),
    a ≫ (@Add.add _ (G U).toAdd x y) = @Add.add _ (G T).toAdd (a ≫ x) (a ≫ y)

def pullGrp (G : ∀ T : Over S, AddCommGroup (T ⟶ X)) (hG : NaturalGroup G)
    {T U : Over S} (a : T ⟶ U) :
    let _ := G U
    let _ := G T
    (U ⟶ X) →+ (T ⟶ X) := by
  let _ : ∀ W : Over S, AddCommGroup (W ⟶ X) := G
  exact AddMonoidHom.mk' (fun x => a ≫ x) (hG _ _ a)

set_option maxHeartbeats 900000 in
lemma image_sub [Flat X.hom] [Flat Y.hom]
    (i : Y ⟶ X) [IsClosedImmersion i.left] (s : X ⟶ Y)
    [QuasiCompact s.left] [IsSchemeTheoreticallyDominant s.left]
    (G : ∀ W : Over S, AddCommGroup (W ⟶ X)) (hG : NaturalGroup G)
    (hs : ∀ (W : Over S) (x y : W ⟶ X),
      let _ := G W
      (x-y) ≫ s ≫ i = x ≫ s ≫ i - y ≫ s ≫ i)
    (T : Over S) (x y : T ⟶ Y) :
    let _ := G T
    Factors i (x ≫ i - y ≫ i) := by
  let _ : ∀ W : Over S, AddCommGroup (W ⟶ X) := G
  have first (W : Over S) (u : W ⟶ Y) (v : W ⟶ X) :
      Factors i (u ≫ i - v ≫ s ≫ i) := by
    refine Factors.extend i s (fun _ a b => a ≫ i - b ≫ s ≫ i) ?_ ?_ u v
    · intro V U a b c
      simp only [Category.assoc]
      exact map_sub (pullGrp G hG a) (b ≫ i) (c ≫ s ≫ i)
    · intro V a b
      exact ⟨(a-b) ≫ s, by simp only [Category.assoc,hs]⟩
  refine Factors.extend i s (fun _ a b => b ≫ i - a ≫ i) ?_ ?_ y x
  · intro V U a b c
    simp only [Category.assoc]
    exact map_sub (pullGrp G hG a) (c ≫ i) (b ≫ i)
  · intro V a b
    rw [Category.assoc]
    exact first _ b a

end
end MerelTower
