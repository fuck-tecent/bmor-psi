import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T7
import Conjectures.Erdos.MerelGeometricProjector.T2

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

variable {k K E Ω C : Type} [Field k] [Field K] [Field E] [Field Ω] [Field C]
    {Y : Over (Spec (CommRingCat.of k))}
    {κ : CommRingCat.of k ⟶ CommRingCat.of K}
    {u : CommRingCat.of k ⟶ CommRingCat.of E}
    {a : CommRingCat.of K ⟶ CommRingCat.of E}
    {s : CommRingCat.of K ⟶ CommRingCat.of Ω}

lemma galois_descend [CharZero K] [IsAlgClosed Ω]
    (hs : let _ := s.hom.toAlgebra; Algebra.IsAlgebraic K Ω)
    (p : aff (κ ≫ s) ⟶ Y)
    (hp : ∀ j : CommRingCat.of Ω ⟶ CommRingCat.of Ω,
      ∀ h : s ≫ j = s, sc j (u := κ ≫ s) (by rw [Category.assoc,h]) ≫ p = p) :
    ∃ r : aff κ ⟶ Y, sc s (u := κ) rfl ≫ r = p := by
  let _ := s.hom.toAlgebra
  have _ : IsAlgClosure K Ω := ⟨inferInstance,hs⟩
  let W := Y.left.affineOpenCover
  let z := center p
  let R := W.X (W.idx z)
  let i : Spec R ⟶ Y.left := W.f (W.idx z)
  have hi : IsOpenImmersion i := by unfold i; infer_instance
  have hr : Set.range p.left ⊆ Set.range i := by
    rintro _ ⟨b,rfl⟩
    have hb : b = IsLocalRing.closedPoint Ω :=
      @Subsingleton.elim (PrimeSpectrum Ω) inferInstance _ _
    rw [hb]
    exact W.covers z
  obtain ⟨t,ht⟩ := Spec.map_surjective (IsOpenImmersion.lift i p.left hr)
  have h : Spec.map t ≫ i = p.left := by rw [ht,IsOpenImmersion.lift_fac]
  obtain ⟨q,hq⟩ := coord_factor s t (by
    intro x
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (t x)).mpr
    intro e
    let j := CommRingCat.ofHom e.toAlgHom.toRingHom
    have hj : s ≫ j = s := CommRingCat.hom_ext (RingHom.ext e.commutes)
    have h₀ : Spec.map j ≫ p.left = p.left := congrArg (fun f => f.left) (hp j hj)
    have h₁ : t ≫ j = t := by
      rw [← Spec.map_inj,← cancel_mono i,Spec.map_comp,Category.assoc,h,h₀]
    exact congrArg (fun f => f x) h₁)
  have hqp : Spec.map s ≫ Spec.map q ≫ i = p.left := by
    rw [← Category.assoc,← Spec.map_comp,hq,h]
  have _ := field_epi s
  refine ⟨Over.homMk (Spec.map q ≫ i) ?_,Over.OverMorphism.ext hqp⟩
  change (Spec.map q ≫ i) ≫ Y.hom = Spec.map κ
  rw [← cancel_epi (Spec.map s),← Category.assoc,hqp,Over.w,← Spec.map_comp]
  rfl

lemma sum_move {I : Type} [Fintype I] {V W : Over (Spec (CommRingCat.of k))}
    (H : GroupLaw Y) (hH : Pulls H) (g : V ⟶ W) (z : I → (W ⟶ Y)) :
    let _ := H V
    let _ := H W
    g ≫ (∑ j, z j) = ∑ j, g ≫ z j := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  exact map_sum (pull H hH g) z Finset.univ

def conjugate (ha : κ ≫ a = u) (y : aff u ⟶ Y) (σ : Emb a s) :
    aff (κ ≫ s) ⟶ Y :=
  sc σ.val (u := u) (by rw [← ha,Category.assoc,σ.property]) ≫ y

lemma reindex [IsAlgClosed Ω] [Fintype (Emb a s)]
    (H : GroupLaw Y) (hH : Pulls H)
    (ha : κ ≫ a = u) (y : aff u ⟶ Y)
    (halg : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    {w : CommRingCat.of k ⟶ CommRingCat.of C}
    (j : CommRingCat.of Ω ⟶ CommRingCat.of C) (hj : (κ ≫ s) ≫ j = w)
    (ρ : Emb a s → (CommRingCat.of E ⟶ CommRingCat.of C))
    (hρ : ∀ σ, a ≫ ρ σ = s ≫ j)
    (hinj : Function.Injective ρ)
    (hbase : ∀ σ, u ≫ ρ σ = w) :
    let _ := H (aff w)
    let _ := H (aff (κ ≫ s))
    sc j hj ≫ (∑ σ : Emb a s, conjugate ha y σ) =
      ∑ σ : Emb a s, sc (ρ σ) (hbase σ) ≫ y := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  obtain ⟨e,he⟩ := emb_permutation halg j ρ hρ hinj
  dsimp only
  rw [sum_move H hH]
  refine (Equiv.sum_comp e (fun σ => sc j hj ≫ conjugate ha y σ)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro σ _
  unfold conjugate
  rw [← Category.assoc]
  refine congrArg (fun t => t ≫ y) (Over.OverMorphism.ext ?_)
  change Spec.map j ≫ Spec.map (e σ).val = Spec.map (ρ σ)
  rw [← Spec.map_comp,he]

lemma trace_descend [CharZero K] [IsAlgClosed Ω] [Fintype (Emb a s)]
    (H : GroupLaw Y) (hH : Pulls H)
    (ha : κ ≫ a = u) (y : aff u ⟶ Y)
    (halg : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (hs : let _ := s.hom.toAlgebra; Algebra.IsAlgebraic K Ω) :
    let _ := H (aff (κ ≫ s))
    ∃ r : aff κ ⟶ Y, sc s (u := κ) rfl ≫ r = ∑ σ : Emb a s, conjugate ha y σ := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  apply galois_descend hs
  intro j hj
  exact reindex H hH ha y halg j (by rw [Category.assoc,hj]) (fun σ => σ.val)
    (fun σ => σ.property.trans hj.symm) Subtype.val_injective
    (fun σ => by rw [← ha,Category.assoc,σ.property])

end
end MGPAuxMerelDifferential.Trace
