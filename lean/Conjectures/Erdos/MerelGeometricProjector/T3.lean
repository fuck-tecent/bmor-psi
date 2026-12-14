import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T2
import Conjectures.Erdos.MerelGeometricProjector.D4

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

open IsLocalRing

variable {k E K : Type} [Field k] [Field E] [Field K]
    {X Y : Over (Spec (CommRingCat.of k))}

lemma residue_in (V : ValuationSubring E) (z : X.left)
    (r : X.left.residueField z ⟶ CommRingCat.of E)
    (f : Spec (CommRingCat.of V) ⟶ X.left)
    (hc : f (closedPoint V) = z)
    (h : Spec.map (ar V E) ≫ f = Spec.map r ≫ X.left.fromSpecResidueField z) :
    ∀ y, r y ∈ V := by
  obtain ⟨t,ht⟩ := through_stalk X.left z f hc
  rw [← ht,← Category.assoc,← Spec.map_comp,
    Scheme.fromSpecResidueField,← Category.assoc,← Spec.map_comp] at h
  have he : t ≫ ar V E = X.left.residue z ≫ r :=
    Spec.map_inj.mp ((cancel_mono _).mp h)
  intro y
  obtain ⟨b,rfl⟩ := X.left.residue_surjective z y
  have h₁ : (t b : V).val = r (X.left.residue z b) :=
    congrArg (fun j => j b) he
  rw [← h₁]
  exact (t b).property

variable [IsIntegral X.left]

lemma local_candidate {B : Type} [CommRing B] [IsLocalRing B]
    (G : GroupLaw X) (hG : Pulls G) (i : Y ⟶ X)
    {u : CommRingCat.of k ⟶ CommRingCat.of B}
    (x : aff u ⟶ X) (hx : center x = genericPoint X.left) (y : aff u ⟶ Y) :
    let _ := G (aff u)
    center (x - y ≫ i) ∈ candidates G i := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let L := ResidueField B
  let t : CommRingCat.of B ⟶ CommRingCat.of L := CommRingCat.ofHom (residue B)
  let a := sc t (u := u) rfl
  have hc : Spec.map t (closedPoint L) = closedPoint B :=
    IsLocalRing.PrimeSpectrum.comap_residue _ _
  refine ⟨L,inferInstance,u ≫ t,a ≫ x,a ≫ y,
    (centered t (u := u) rfl x hc).trans hx,?_⟩
  have he := centered t (u := u) rfl (x - y ≫ i) hc
  rw [pre_sub G hG,← Category.assoc] at he
  exact he

set_option maxHeartbeats 1800000 in
lemma minimal_integral [IsProper Y.hom]
    (G : GroupLaw X) (hG : Pulls G) (i : Y ⟶ X) (z : X.left)
    (hm : ∀ y ∈ candidates G i, z ⤳ y → y = z)
    {κ : CommRingCat.of k ⟶ CommRingCat.of K} (x : aff κ ⟶ X)
    (hx : center x = genericPoint X.left)
    {u : CommRingCat.of k ⟶ CommRingCat.of E}
    (a : CommRingCat.of K ⟶ CommRingCat.of E) (ha : κ ≫ a = u)
    (r : X.left.residueField z ⟶ CommRingCat.of E)
    (y : aff u ⟶ Y)
    (h : let _ := G (aff u)
      (sc a ha ≫ x - y ≫ i).left = Spec.map r ≫ X.left.fromSpecResidueField z)
    (V : ValuationSubring E) (hV : ∀ b : K, a b ∈ V) :
    ∀ b, r b ∈ V := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let a₀ : CommRingCat.of K ⟶ CommRingCat.of V :=
    CommRingCat.ofHom (a.hom.codRestrict V.toSubring hV)
  let w := κ ≫ a₀
  have hw : w ≫ ar V E = u := by
    unfold w
    rw [Category.assoc,show a₀ ≫ ar V E = a from rfl,ha]
  let x₀ := sc a₀ (u := κ) rfl ≫ x
  obtain ⟨y₀,hy₀⟩ := proper_lift hw y
  have hx₀ : sc (ar V E) hw ≫ x₀ = sc a ha ≫ x := by
    unfold x₀
    rw [← Category.assoc,sc_comp]
    rfl
  let f := x₀ - y₀ ≫ i
  have hf : sc (ar V E) hw ≫ f = sc a ha ≫ x - y ≫ i := by
    unfold f
    rw [pre_sub G hG,hx₀,← Category.assoc,hy₀]
  have hf' : Spec.map (ar V E) ≫ f.left = Spec.map r ≫ X.left.fromSpecResidueField z :=
    (congrArg (fun g => g.left) hf).trans h
  have hz : center (sc (ar V E) hw ≫ f) = z := by
    change (Spec.map (ar V E) ≫ f.left) (closedPoint E) = z
    rw [hf']
    exact X.left.fromSpecResidueField_apply z (Spec.map r (closedPoint E))
  have h₀ : center x₀ = genericPoint X.left := (field_center a₀ (u := κ) rfl x).trans hx
  apply residue_in (X := X) V z r f.left _ hf'
  apply hm (center f) (local_candidate G hG i x₀ h₀ y₀)
  rw [← hz]
  exact specializes_center (ar V E) hw f

end
end MGPAuxMerelDifferential.Trace
