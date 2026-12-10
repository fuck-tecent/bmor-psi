import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.Spec
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ParshinFibre

namespace Fwd

variable {A k : Type} [CommRing A] [CommRing k] {Z' : Scheme.{0}}

theorem nodeRing_mk_gen (b : A) :
    (Ideal.Quotient.mk (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b}) :
      MvPolynomial (Fin 2) A →+* NodeRing b)
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C b) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem algebraMap_nodeRing (b a : A) :
    algebraMap A (NodeRing b) a = Ideal.Quotient.mk _ (MvPolynomial.C a) := rfl

/-- Coefficient change `A[x0,x1]/(x0 x1 - b) → k[x0,x1]/(x0 x1 - φ b)`. -/
noncomputable def nodeMap (φ : A →+* k) (b : A) : NodeRing b →+* NodeRing (φ b) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.map φ)) (by
    intro a ha
    rw [← RingHom.mem_ker]
    refine (Ideal.span_le.mpr ?_) ha
    rintro _ rfl
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply]
    simp only [map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    exact nodeRing_mk_gen (φ b))

theorem nodeMap_mk (φ : A →+* k) (b : A) (p : MvPolynomial (Fin 2) A) :
    nodeMap φ b (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (MvPolynomial.map φ p) := rfl

theorem nodeMap_comm (φ : A →+* k) (b : A) :
    (nodeMap φ b).comp (algebraMap A (NodeRing b)) = (algebraMap k (NodeRing (φ b))).comp φ := by
  ext a
  simp only [RingHom.comp_apply, algebraMap_nodeRing, nodeMap_mk, MvPolynomial.map_C]

/-- Universal map out of `k[x0,x1]/(x0 x1 - φ b)`. -/
noncomputable def nodeDesc {T : Type} [CommRing T] (φ : A →+* k) (b : A)
    (l : NodeRing b →+* T) (r : k →+* T) (h : l.comp (algebraMap A _) = r.comp φ) :
    NodeRing (φ b) →+* T :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom r fun j => l (Ideal.Quotient.mk _ (MvPolynomial.X j)))
    (by
      intro a ha
      rw [← RingHom.mem_ker]
      refine (Ideal.span_le.mpr ?_) ha
      rintro _ rfl
      rw [SetLike.mem_coe, RingHom.mem_ker]
      have hb := congrArg (fun g => g b) h
      simp only [RingHom.comp_apply] at hb
      simp only [map_sub, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
      rw [← hb, algebraMap_nodeRing, ← map_mul, ← map_mul, ← map_sub, ← map_sub,
        nodeRing_mk_gen, map_zero])

theorem nodeRing_hom_ext {T : Type} [CommRing T] {c : k} {g₁ g₂ : NodeRing c →+* T}
    (hC : ∀ a, g₁ (Ideal.Quotient.mk _ (MvPolynomial.C a)) = g₂ (Ideal.Quotient.mk _ (MvPolynomial.C a)))
    (hX : ∀ j, g₁ (Ideal.Quotient.mk _ (MvPolynomial.X j)) = g₂ (Ideal.Quotient.mk _ (MvPolynomial.X j))) :
    g₁ = g₂ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a; exact hC a
  · intro j; exact hX j

theorem isPushout_nodeRing (φ : A →+* k) (b : A) :
    IsPushout (CommRingCat.ofHom (algebraMap A (NodeRing b))) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (nodeMap φ b)) (CommRingCat.ofHom (algebraMap k (NodeRing (φ b)))) := by
  have w : CommRingCat.ofHom (algebraMap A (NodeRing b)) ≫ CommRingCat.ofHom (nodeMap φ b) =
      CommRingCat.ofHom φ ≫ CommRingCat.ofHom (algebraMap k (NodeRing (φ b))) := by
    ext1
    exact nodeMap_comm φ b
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w) ?_
  refine PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (nodeDesc φ b s.inl.hom s.inr.hom
      (congrArg CommRingCat.Hom.hom s.condition))) ?_ ?_ ?_
  · intro s
    ext1
    apply nodeRing_hom_ext
    · intro a
      have hb := congrArg (fun g => g.hom a) s.condition
      simpa [nodeDesc, nodeMap_mk, algebraMap_nodeRing] using hb.symm
    · intro j
      simp [nodeDesc, nodeMap_mk]
  · intro s
    ext1
    ext c
    simp [nodeDesc, algebraMap_nodeRing]
  · intro s m h1 h2
    ext1
    apply nodeRing_hom_ext
    · intro a
      have := congrArg (fun g => g.hom a) h2
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
      rw [← algebraMap_nodeRing, this]
      simp [nodeDesc, algebraMap_nodeRing]
    · intro j
      have := congrArg (fun g => g.hom (Ideal.Quotient.mk _ (MvPolynomial.X j))) h1
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, nodeMap_mk,
        MvPolynomial.map_X] at this
      rw [this]
      simp [nodeDesc]


theorem node_baseChange {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) (φ : A →+* k)
    (o : Spec (.of k) ⟶ Spec (.of A)) (ho : Spec.map (CommRingCat.ofHom φ) = o)
    (y' : ↥(pullback f o)) (b : A) (hn : Node f (pullback.fst f o y') b) :
    Node (pullback.snd f o) y' (φ b) := by
  obtain ⟨Y, u, v, z, hu, hv, comm, hz, hX⟩ := hn
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_nodeRing φ b)
  rw [ho] at sq
  have hlift : (pullback.fst u (pullback.fst f o) ≫ v) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (NodeRing b))) =
      (pullback.snd u (pullback.fst f o) ≫ pullback.snd f o) ≫ o := by
    rw [Category.assoc, ← comm, ← Category.assoc, pullback.condition, Category.assoc,
      pullback.condition, Category.assoc]
  let v' := sq.lift _ _ hlift
  have hv1 : v' ≫ Spec.map (CommRingCat.ofHom (nodeMap φ b)) =
      pullback.fst u (pullback.fst f o) ≫ v := sq.lift_fst _ _ hlift
  have hv2 : v' ≫ Spec.map (CommRingCat.ofHom (algebraMap k (NodeRing (φ b)))) =
      pullback.snd u (pullback.fst f o) ≫ pullback.snd f o := sq.lift_snd _ _ hlift
  have outer : IsPullback (pullback.fst u (pullback.fst f o))
      (v' ≫ Spec.map (CommRingCat.ofHom (algebraMap k (NodeRing (φ b)))))
      (v ≫ Spec.map (CommRingCat.ofHom (algebraMap A (NodeRing b)))) o := by
    rw [hv2, ← comm]
    exact (IsPullback.of_hasPullback u (pullback.fst f o)).paste_vert
      (IsPullback.of_hasPullback f o)
  have top : IsPullback (pullback.fst u (pullback.fst f o)) v' v
      (Spec.map (CommRingCat.ofHom (nodeMap φ b))) :=
    IsPullback.of_bot outer hv1.symm sq
  have hv' : Etale v' := MorphismProperty.of_isPullback (P := @Etale) top hv
  have hu' : Etale (pullback.snd u (pullback.fst f o)) :=
    MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback u _) hu
  obtain ⟨z', hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := u)
    (g := pullback.fst f o) z y' hz
  refine ⟨_, pullback.snd u (pullback.fst f o), v', z', hu', hv', hv2.symm, hz2, fun j => ?_⟩
  have hpt : (Spec.map (CommRingCat.ofHom (nodeMap φ b))) (v' z') = v z := by
    rw [← Scheme.Hom.comp_apply, hv1, Scheme.Hom.comp_apply, hz1]
  have hmem := hX j
  rw [← hpt] at hmem
  have hj : nodeMap φ b (Ideal.Quotient.mk _ (MvPolynomial.X j)) =
      Ideal.Quotient.mk _ (MvPolynomial.X j) := by
    rw [nodeMap_mk, MvPolynomial.map_X]
  rw [← hj]
  exact hmem

theorem node_zero_baseChange {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of A))
    (o : Spec (.of K) ⟶ Spec (.of A)) (y' : ↥(pullback f o)) (π : A) (m : ℕ) (hm : 0 < m)
    (hπ : π ∈ (f (pullback.fst f o y')).asIdeal)
    (hn : Node f (pullback.fst f o y') (π ^ m)) :
    Node (pullback.snd f o) y' 0 := by
  let φ : A →+* K := (Spec.preimage o).hom
  have ho : Spec.map (CommRingCat.ofHom φ) = o := by
    simp only [φ, CommRingCat.ofHom_hom, Spec.map_preimage]
  have h := node_baseChange f φ o ho y' (π ^ m) hn
  have hpt : f (pullback.fst f o y') = o (pullback.snd f o y') := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  rw [hpt] at hπ
  have hπ' : π ∈ (Spec.map (CommRingCat.ofHom φ) (pullback.snd f o y')).asIdeal := by
    rw [ho]; exact hπ
  have hbot : (pullback.snd f o y').asIdeal = ⊥ := by
    rw [Subsingleton.elim (pullback.snd f o y') default]
    rfl
  have hφ : φ π = 0 := by
    have : φ π ∈ (pullback.snd f o y').asIdeal := hπ'
    rw [hbot] at this
    exact this
  have h0 : φ (π ^ m) = 0 := by
    rw [map_pow, hφ, zero_pow hm.ne']
  rw [h0] at h
  exact h

theorem formallySmooth_baseChange {Z X : Scheme.{0}} (f : X ⟶ Z) (o : Z' ⟶ Z)
    [LocallyOfFinitePresentation f] (y' : ↥(pullback f o))
    (hs : (f.stalkMap (pullback.fst f o y')).hom.FormallySmooth) :
    ((pullback.snd f o).stalkMap y').hom.FormallySmooth := by
  let U := f.smoothLocus
  have hU : Smooth (U.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact Scheme.Opens.ι_preimage_self U
  let W := (pullback.fst f o) ⁻¹ᵁ U
  have sq : IsPullback (pullback.fst f o ∣_ U) (W.ι ≫ pullback.snd f o) (U.ι ≫ f) o :=
    (isPullback_morphismRestrict (pullback.fst f o) U).paste_vert (IsPullback.of_hasPullback f o)
  have hW : Smooth (W.ι ≫ pullback.snd f o) := MorphismProperty.of_isPullback (P := @Smooth) sq hU
  have h := (W.ι ≫ pullback.snd f o).smoothLocus_eq_top
  rw [← Scheme.Hom.preimage_smoothLocus_eq] at h
  have hy : y' ∈ W := hs
  have : (⟨y', hy⟩ : W) ∈ W.ι ⁻¹ᵁ (pullback.snd f o).smoothLocus := by
    rw [h]; trivial
  exact this

/-- Forward direction, given the thickness dichotomy of `AlpogeParshinNodeThickness` for `f`. -/
theorem geomFibres_of_thick {A : Type} [CommRing A] [IsNoetherianRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) [IsProper f]
    (H : ∀ y : X, ¬ (f.stalkMap y).hom.FormallySmooth →
      ∃ m, 0 < m ∧ ∃ π ∈ (f y).asIdeal, Node f y (π ^ m)) :
    GeomFibres f := by
  intro K _ _ o y'
  by_cases hs : (f.stalkMap (pullback.fst f o y')).hom.FormallySmooth
  · exact Or.inl (formallySmooth_baseChange f o y' hs)
  · obtain ⟨m, hm, π, hπ, hn⟩ := H _ hs
    exact Or.inr (node_zero_baseChange f o y' π m hm hπ hn)

end Fwd

/-- PG1: the forward direction `model ⇒ geometric fibres are smooth or split nodes`. -/
theorem fwd : FwdStmt := by
  intro E A _ _ _ _ _ _ C t _ _ _ X f i hm
  have hp : IsProper f := hm.2.1
  have NT := Conjectures.JoshiAbc.AlpogeParshinNodeThickness E A C t X f i hm
  refine Fwd.geomFibres_of_thick f fun y hs => ?_
  obtain ⟨m, hthick⟩ := (NT.1 y).1.mp hs
  have hpos := ((NT.1 y).2 m hthick).1
  obtain ⟨π, hπ, -, hn⟩ := hthick
  exact ⟨m, hpos, π, hπ, hn⟩


end ParshinFibre
