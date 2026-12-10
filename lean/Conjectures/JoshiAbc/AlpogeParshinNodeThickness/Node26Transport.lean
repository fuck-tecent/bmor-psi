import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Necessary
import Mathlib.AlgebraicGeometry.PullbackCarrier

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoldbachNode

namespace ParshinThickness

noncomputable abbrev nodeBase {A : Type} [CommRing A] (b : A) :
    Spec (.of (NodeRing b)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A _))

abbrev coordinateCrossing {A : Type} [CommRing A] (b : A) (q : PrimeSpectrum (NodeRing b)) :=
  ∀ i, coord b i ∈ q.asIdeal

/-- Transport a chart across a common étale neighbourhood that matches crossings
over the specified point of the base. -/
theorem node_transport {A : Type} [CommRing A] {X : Scheme.{0}} {f : X ⟶ Spec (.of A)}
    {y : X} {b c : A} {W : Scheme.{0}} (l : W ⟶ Spec (.of (NodeRing b)))
    (r : W ⟶ Spec (.of (NodeRing c))) [Etale l] [Etale r]
    (hcomm : l ≫ nodeBase b = r ≫ nodeBase c)
    (lift : ∀ q, nodeBase b q = f y → coordinateCrossing b q →
      ∃ w, l w = q ∧ coordinateCrossing c (r w)) (h : Node f y b) : Node f y c := by
  obtain ⟨Y,u,v,z,hu,hv,base,hz,cross⟩ := h
  have hb : nodeBase b (v z) = f y := by
    exact ((congrArg (fun t : Y ⟶ Spec (.of A) => t z) base).symm).trans (congrArg f hz)
  obtain ⟨w, hw, hwc⟩ := lift (v z) hb cross
  obtain ⟨s,hs,ht⟩ := Scheme.Pullback.exists_preimage_pullback z w hw.symm
  refine ⟨pullback v l, pullback.fst v l ≫ u, pullback.snd v l ≫ r, s,
    inferInstance, inferInstance, ?_, ?_, ?_⟩
  · change (pullback.fst v l ≫ u) ≫ f = (pullback.snd v l ≫ r) ≫ nodeBase c
    rw [Category.assoc, base, ← Category.assoc, pullback.condition, Category.assoc,
      hcomm, Category.assoc]
  · exact (congrArg u hs).trans hz
  · change coordinateCrossing c (r (pullback.snd v l s))
    rwa [ht]

noncomputable abbrev nodeOpenMap {A : Type} [CommRing A] (b c : A) :=
  Spec.map (CommRingCat.ofHom (algebraMap (NodeRing b) (Localization.Away (scalar b c))))

theorem point_in_node_open {A : Type} [CommRing A] (b c : A) (q : PrimeSpectrum (NodeRing b))
    (hc : c ∉ (nodeBase b q).asIdeal) : ∃ w, nodeOpenMap b c w = q := by
  change q ∈ Set.range (PrimeSpectrum.comap
    (algebraMap (NodeRing b) (Localization.Away (scalar b c))))
  rw [PrimeSpectrum.localization_away_comap_range _ (scalar b c)]
  exact hc

theorem node_iff_of_open_equiv {A : Type} [CommRing A] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of A)} {y : X} (b d c : A) (hc : c ∉ (f y).asIdeal)
    (e : Spec (.of (Localization.Away (scalar b c))) ≅
      Spec (.of (Localization.Away (scalar d c))))
    (comm : nodeOpenMap b c ≫ nodeBase b = (e.hom ≫ nodeOpenMap d c) ≫ nodeBase d)
    (matchCross : ∀ w, coordinateCrossing b (nodeOpenMap b c w) ↔
      coordinateCrossing d (nodeOpenMap d c (e.hom w))) : Node f y b ↔ Node f y d := by
  let l := nodeOpenMap b c
  let r := e.hom ≫ nodeOpenMap d c
  constructor
  · apply node_transport l r comm
    intro q hq cross
    obtain ⟨w,hw⟩ := point_in_node_open b c q (hq.symm ▸ hc)
    exact ⟨w,hw,(matchCross w).mp (hw.symm ▸ cross)⟩
  · apply node_transport r l comm.symm
    intro q hq cross
    obtain ⟨w,hw⟩ := point_in_node_open d c q (hq.symm ▸ hc)
    have hi : e.hom (e.inv w) = w := by
      change (e.inv ≫ e.hom) w = w
      rw [e.inv_hom_id]
      rfl
    have he : r (e.inv w) = q := (congrArg (nodeOpenMap d c) hi).trans hw
    exact ⟨e.inv w, he, (matchCross _).mpr (he.symm ▸ cross)⟩

end ParshinThickness
