import Mathlib
import Conjectures.Erdos.MerelEndomorphismRank.IntegralDim
import Conjectures.Erdos.MerelEndomorphismRank.Translation
import Conjectures.Erdos.MerelEndomorphismRank.Image

namespace MerelTower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

def ClosedGroup {S : Scheme.{0}} {X Y : Over S}
    (i : Y ⟶ X) (G : ∀ T : Over S, AddCommGroup (T ⟶ X)) : Prop :=
  ∀ (T : Over S) (x y : T ⟶ Y),
    let _ := G T
    Factors i (x ≫ i - y ≫ i)

set_option maxHeartbeats 1200000 in
private lemma reflect_pair {S : Scheme.{0}} {X Y : Over S}
    (i : Y ⟶ X) [IsClosedImmersion i.left]
    (G : ∀ T : Over S, AddCommGroup (T ⟶ X)) (hG : NaturalGroup G)
    (hs : ClosedGroup i G) (x y : Over.mk (𝟙 S) ⟶ Y) :
    ∃ (u : Y.left ≅ Y.left) (v : X.left ≅ X.left),
      u.hom ≫ Y.hom = Y.hom ∧ x.left ≫ u.hom = y.left ∧
      u.hom ≫ i.left = i.left ≫ v.hom ∧ v.hom ≫ v.hom = 𝟙 _ := by
  let _ : ∀ T : Over S, AddCommGroup (T ⟶ X) := G
  let P := Over.mk (𝟙 S)
  let p : X ⟶ P := Over.homMk X.hom (Category.comp_id _)
  let u : X ⟶ X := (p ≫ x ≫ i) - (𝟙 X - (p ≫ y ≫ i))
  have step (T : Over S) (z : T ⟶ X) :
      z ≫ u = ((z ≫ p) ≫ x ≫ i) - (z - ((z ≫ p) ≫ y ≫ i)) := by
    change (pullGrp G hG z) ((p ≫ x ≫ i) - (𝟙 X - (p ≫ y ≫ i))) = _
    rw [map_sub, map_sub]
    change z ≫ p ≫ x ≫ i - (z ≫ 𝟙 X - z ≫ p ≫ y ≫ i) = _
    simp only [Category.assoc, Category.comp_id]
  have up : u ≫ p = p := Over.OverMorphism.ext (Over.w u)
  have uu : u ≫ u = 𝟙 X := by
    rw [step, up]
    unfold u
    abel
  have xp : (x ≫ i) ≫ p = 𝟙 P := by
    apply Over.OverMorphism.ext
    exact Over.w (x ≫ i)
  have ux : (x ≫ i) ≫ u = y ≫ i := by
    rw [step, xp, Category.id_comp, Category.id_comp]
    abel
  have mem : Factors i (i ≫ u) := by
    rw [step]
    obtain ⟨w,hw⟩ := hs Y (𝟙 Y) ((i ≫ p) ≫ y)
    rw [Category.id_comp, Category.assoc] at hw
    rw [← hw, ← Category.assoc (i ≫ p) x i]
    exact hs Y _ w
  obtain ⟨w,hw⟩ := mem
  have hi : w.left ≫ i.left = i.left ≫ u.left := congrArg (fun f => f.left) hw
  have hu : u.left ≫ u.left = 𝟙 _ := congrArg (fun f => f.left) uu
  have hw' : w.left ≫ w.left = 𝟙 _ := by
    rw [← cancel_mono i.left, Category.assoc, hi, ← Category.assoc, hi,
      Category.assoc, hu, Category.comp_id, Category.id_comp]
  refine ⟨⟨w.left,w.left,hw',hw'⟩,⟨u.left,u.left,hu,hu⟩,Over.w w,?_,hi,hu⟩
  change x.left ≫ w.left = y.left
  rw [← cancel_mono i.left, Category.assoc, hi, ← Category.assoc]
  exact congrArg (fun f => f.left) ux

variable {F : Type} [Field F] [IsAlgClosed F]
    {X Y : Over (Spec (CommRingCat.of F))}

set_option maxHeartbeats 1200000 in
lemma homogeneous_image [ConnectedSpace X.left] [LocallyOfFiniteType X.hom]
    [AlgebraicGeometry.IsReduced Y.left] [Nonempty Y.left] [LocallyOfFiniteType Y.hom]
    (i : Y ⟶ X) [IsClosedImmersion i.left]
    (G : ∀ T, AddCommGroup (T ⟶ X)) (hG : NaturalGroup G)
    (hs : ClosedGroup i G) :
    Smooth Y.hom ∧ (Set.range i.left ≠ Set.univ → interior (Set.range i.left) = ∅) := by
  have tr (x y : Y.left) (hx : x ∈ closedPoints Y.left) (hy : y ∈ closedPoints Y.left) :
      ∃ (u : Y.left ≅ Y.left) (v : X.left ≅ X.left),
        u.hom ≫ Y.hom = Y.hom ∧ u.hom x = y ∧
        u.hom ≫ i.left = i.left ≫ v.hom ∧ v.hom ≫ v.hom = 𝟙 _ := by
    obtain ⟨u,v,hu,hw,hi,hv⟩ := reflect_pair i G hG hs
      (Over.homMk (pointOfClosedPoint Y.hom x hx) (pointOfClosedPoint_comp _ _ _))
      (Over.homMk (pointOfClosedPoint Y.hom y hy) (pointOfClosedPoint_comp _ _ _))
    refine ⟨u,v,hu,?_,hi,hv⟩
    change pointOfClosedPoint Y.hom x hx ≫ u.hom = pointOfClosedPoint Y.hom y hy at hw
    have h := congrArg (fun f : Spec (CommRingCat.of F) ⟶ Y.left => f (IsLocalRing.closedPoint F)) hw
    change u.hom (pointOfClosedPoint Y.hom x hx (IsLocalRing.closedPoint F)) =
      pointOfClosedPoint Y.hom y hy (IsLocalRing.closedPoint F) at h
    have hx' := pointOfClosedPoint_apply Y.hom x hx (IsLocalRing.closedPoint F)
    have hy' := pointOfClosedPoint_apply Y.hom y hy (IsLocalRing.closedPoint F)
    exact (congrArg (fun z => u.hom z) hx'.symm).trans (h.trans hy')
  constructor
  · apply smooth_trans
    intro x y hx hy
    obtain ⟨u,_,hu,hw,_⟩ := tr x y hx hy
    exact ⟨u,hu,hw⟩
  · refine no_interior X.hom _ i.left.isClosedEmbedding.isClosed_range ?_
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hx hy
    have cp (z : Y.left) (hz : i.left z ∈ closedPoints X.left) : z ∈ closedPoints Y.left := by
      have he : i.left ⁻¹' ({i.left z} : Set X.left) = {z} := by
        ext x
        exact i.left.isClosedEmbedding.injective.eq_iff
      change IsClosed ({z} : Set Y.left)
      rw [← he]
      exact IsClosed.preimage i.left.continuous hz
    obtain ⟨u,v,_,hu,hi,hv⟩ := tr x y (cp _ hx) (cp _ hy)
    have comm (w : Y.left) : i.left (u.hom w) = v.hom (i.left w) :=
      congrArg (fun f : Y.left ⟶ X.left => f w) hi
    refine ⟨v,?_,(comm x).symm.trans (congrArg (fun z => i.left z) hu)⟩
    ext z
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨u.hom b,?_⟩
      rw [comm,hb]
      exact congrArg (fun w : X.left ⟶ X.left => w z) hv
    · rintro ⟨b,rfl⟩
      exact ⟨u.hom b,comm b⟩

private lemma bigger {U : Scheme.{0}} [TopologicalSpace.NoetherianSpace U] {C : Set U}
    (hc : IsClosed C) (he : interior C = ∅) (x : U) (hx : x ∈ C) :
    ∃ y : U, y ⤳ x ∧ x ≠ y := by
  let A := irreducibleComponent x
  have hi : IsIrreducible A := isIrreducible_irreducibleComponent
  have ha : closure ({hi.genericPoint} : Set U) = A :=
    hi.closure_genericPoint isClosed_irreducibleComponent
  refine ⟨hi.genericPoint,specializes_iff_mem_closure.mpr (ha.ge mem_irreducibleComponent),?_⟩
  intro h
  rw [← h] at ha
  obtain ⟨V,hV,⟨v,hv⟩,hVA⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent A
      (irreducibleComponent_mem_irreducibleComponents x)
  have hAC : A ⊆ C := ha ▸ closure_minimal (Set.singleton_subset_iff.mpr hx) hc
  have hn := interior_maximal (hVA.trans hAC) hV hv
  exact he.le hn

omit [IsAlgClosed F] in
private lemma noeth (X : Over (Spec (CommRingCat.of F))) [IsProper X.hom] :
    TopologicalSpace.NoetherianSpace X.left := by
  have _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have _ : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have _ : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  infer_instance

omit [IsAlgClosed F] in
set_option maxHeartbeats 900000 in
lemma image_dimension [ConnectedSpace Y.left] [Nontrivial Y.left]
    [IsProper X.hom] [IsProper Y.hom]
    (p : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ Y) (i : Y ⟶ X) [IsClosedImmersion i.left]
    (h : interior (Set.range i.left) = ∅)
    (g : ℕ) (hg : topologicalKrullDim X.left ≤ g) :
    ∃ b : ℕ, 1 ≤ b ∧ b < g ∧ topologicalKrullDim Y.left = b := by
  have _ : TopologicalSpace.NoetherianSpace X.left := noeth X
  have _ : TopologicalSpace.NoetherianSpace Y.left := noeth Y
  let _ : PartialOrder X.left := specializationOrder X.left
  let _ : PartialOrder Y.left := specializationOrder Y.left
  unfold topologicalKrullDim at hg ⊢
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.left))] at hg
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y.left))]
  have hmono : StrictMono i.left := by
    intro x y hxy
    exact lt_of_le_of_ne (i.left.continuous.specialization_monotone hxy.le)
      (i.left.isClosedEmbedding.injective.ne hxy.ne)
  have hlo : 1 ≤ Order.krullDim Y.left := by
    have _ : IsClosedImmersion p.left := isClosedImmersion_of_comp_eq_id Y.hom p.left (Over.w p)
    let x := p.left (IsLocalRing.closedPoint F)
    have hx : IsClosed ({x} : Set Y.left) := by
      have e : Set.range p.left = {x} := by
        ext w
        constructor
        · rintro ⟨b,rfl⟩
          exact congrArg (fun c => p.left c) (@Subsingleton.elim (PrimeSpectrum F) inferInstance b (IsLocalRing.closedPoint F))
        · rintro rfl
          exact ⟨IsLocalRing.closedPoint F,rfl⟩
      exact e ▸ p.left.isClosedEmbedding.isClosed_range
    have hi : interior ({x} : Set Y.left) = ∅ := by
      by_contra hc
      obtain ⟨w,hw⟩ := Set.nonempty_iff_ne_empty.mpr hc
      have eq : interior ({x} : Set Y.left) = {x} :=
        Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr
          ((show w = x from interior_subset hw) ▸ hw))
      have cl : IsClopen ({x} : Set Y.left) := ⟨hx,eq ▸ isOpen_interior⟩
      obtain ⟨b,hb⟩ := exists_ne x
      exact hb ((cl.eq_univ (Set.singleton_nonempty x)).ge (Set.mem_univ b))
    obtain ⟨y,hy,hn⟩ := bigger hx hi x rfl
    exact Order.one_le_krullDim_iff.mpr ⟨x,y,lt_of_le_of_ne hy hn⟩
  have hhi : Order.krullDim Y.left < g := by
    by_contra! hge
    obtain ⟨l,hl⟩ := Order.le_krullDim_iff.mp hge
    obtain ⟨z,hz,hne⟩ := bigger i.left.isClosedEmbedding.isClosed_range h
      (i.left l.last) (Set.mem_range_self _)
    let l' := l.map i.left hmono
    have hlt : l'.last < z := lt_of_le_of_ne hz hne
    have hbad := Order.LTSeries.length_le_krullDim (l'.snoc z hlt)
    rw [RelSeries.snoc_length] at hbad
    have he : l'.length = g := hl
    rw [he] at hbad
    exact (Nat.not_succ_le_self g) (by exact_mod_cast (hbad.trans hg))
  have _ : FiniteDimensionalOrder Y.left :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,(hhi.trans_le le_top).ne⟩
  have hb := Order.krullDim_eq_length_of_finiteDimensionalOrder (α := Y.left)
  rw [hb] at hlo hhi
  exact ⟨_,by exact_mod_cast hlo,by exact_mod_cast hhi,hb⟩

end
end MerelTower
