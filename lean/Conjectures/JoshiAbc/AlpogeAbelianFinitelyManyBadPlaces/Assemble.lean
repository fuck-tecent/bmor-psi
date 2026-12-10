import Conjectures.JoshiAbc.AlpogeAbelianFinitelyManyBadPlaces.Glue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open IsLocalRing

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite AlgebraicGeometry

section KAlg

variable {K F : Type} [Field K] [Field F]

theorem cl_mono (φ : K →+* F) (G : Set F) {T T' : Finset K} (h : T ⊆ T') :
    Subring.closure (G ∪ φ '' (T : Set K)) ≤ Subring.closure (G ∪ φ '' (T' : Set K)) :=
  Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.mpr h)))

theorem closure_descent (φ : K →+* F) (G : Set F) {x : F}
    (hx : x ∈ Subring.closure (G ∪ Set.range φ)) :
    ∃ T : Finset K, x ∈ Subring.closure (G ∪ φ '' (T : Set K)) := by
  classical
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨t, rfl⟩
    · exact ⟨∅, Subring.subset_closure (Or.inl hy)⟩
    · exact ⟨{t}, Subring.subset_closure (Or.inr ⟨t, by simp, rfl⟩)⟩
  | zero => exact ⟨∅, Subring.zero_mem _⟩
  | one => exact ⟨∅, Subring.one_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨T1, h1⟩ := ha
    obtain ⟨T2, h2⟩ := hb
    exact ⟨T1 ∪ T2, Subring.add_mem _ (cl_mono φ G Finset.subset_union_left h1)
      (cl_mono φ G Finset.subset_union_right h2)⟩
  | neg a _ ha =>
    obtain ⟨T1, h1⟩ := ha
    exact ⟨T1, Subring.neg_mem _ h1⟩
  | mul a b _ _ ha hb =>
    obtain ⟨T1, h1⟩ := ha
    obtain ⟨T2, h2⟩ := hb
    exact ⟨T1 ∪ T2, Subring.mul_mem _ (cl_mono φ G Finset.subset_union_left h1)
      (cl_mono φ G Finset.subset_union_right h2)⟩

theorem closure_le_adjoin {R : Type} [CommRing R] [Algebra R F] (φ : K →+* F) (κ : R →+* K)
    (hal : ∀ r, algebraMap R F r = φ (κ r)) (G : Set F) (T : Finset K)
    (hT : ∀ t ∈ T, t ∈ Set.range κ) {x : F}
    (hx : x ∈ Subring.closure (G ∪ φ '' (T : Set K))) : x ∈ Algebra.adjoin R G := by
  have : Subring.closure (G ∪ φ '' (T : Set K)) ≤ (Algebra.adjoin R G).toSubring := by
    rw [Subring.closure_le]
    rintro y (hy | ⟨t, ht, rfl⟩)
    · exact Algebra.subset_adjoin hy
    · obtain ⟨r, rfl⟩ := hT t ht
      change φ (κ r) ∈ Algebra.adjoin R G
      rw [← hal]
      exact Subalgebra.algebraMap_mem _ r
  exact this hx

/-- Finite family descent. -/
theorem finset_descent (φ : K →+* F) (O : Finset (F × Set F))
    (hO : ∀ o ∈ O, o.1 ∈ Subring.closure (o.2 ∪ Set.range φ)) :
    ∃ T : Finset K, ∀ o ∈ O, o.1 ∈ Subring.closure (o.2 ∪ φ '' (T : Set K)) := by
  classical
  induction O using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert a O ha ih =>
    obtain ⟨T1, h1⟩ := ih (fun o ho => hO o (Finset.mem_insert_of_mem ho))
    obtain ⟨T2, h2⟩ := closure_descent φ a.2 (hO a (Finset.mem_insert_self a O))
    refine ⟨T1 ∪ T2, fun o ho => ?_⟩
    rcases Finset.mem_insert.mp ho with rfl | ho
    · exact cl_mono φ _ Finset.subset_union_right h2
    · exact cl_mono φ _ Finset.subset_union_left (h1 o ho)

theorem mem_closure_image {A B : Type} [Ring A] [Ring B] (g : A →+* B) {s : Set A} {x : A}
    (hx : x ∈ Subring.closure s) : g x ∈ Subring.closure (g '' s) := by
  rw [← RingHom.map_closure]
  exact Subring.mem_map.mpr ⟨x, hx, rfl⟩

theorem span_transfer [DecidableEq F] {A B : Type} [CommRing A] [CommRing B] (r : A →+* B) (gA : A →+* F)
    (gB : B →+* F) (hcomp : ∀ a, gB (r a) = gA a) (hinj : Function.Injective gA) (H : Finset A)
    (hspan : Ideal.span ((r : A → B) '' (H : Set A)) = ⊤) :
    ∃ c : F → F, (∀ y ∈ H.image gA, c y ∈ gB.range) ∧ ∑ y ∈ H.image gA, c y * y = 1 := by
  classical
  have h1 : (1 : B) ∈ Ideal.span ((H.image r : Finset B) : Set B) := by
    rw [Finset.coe_image, hspan]; trivial
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp h1
  have rinj : ∀ x ∈ H, ∀ y ∈ H, r x = r y → x = y := fun x _ y _ hxy => by
    apply hinj; rw [← hcomp, ← hcomp, hxy]
  rw [Finset.sum_image rinj] at hc
  refine ⟨fun y => gB (c (r (Function.invFun gA y))), ?_, ?_⟩
  · intro y _
    exact ⟨_, rfl⟩
  · rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    have := congrArg gB hc
    rw [map_sum, map_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only []
    rw [Function.leftInverse_invFun hinj a, smul_eq_mul, map_mul, hcomp]

end KAlg

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite AlgebraicGeometry

section KGeo

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]

/-- The germ map of a nonempty open into the function field. -/
noncomputable def gW (W : X.Opens) (h : (W : Set X).Nonempty) : Γ(X, W) →+* X.functionField :=
  haveI : Nonempty W := ⟨⟨_, h.some_mem⟩⟩
  (X.germToFunctionField W).hom

theorem gW_res {W W' : X.Opens} (hle : W' ≤ W) (h : (W : Set X).Nonempty)
    (h' : (W' : Set X).Nonempty) (a : Γ(X, W)) :
    gW W' h' (X.presheaf.map (homOfLE hle).op a) = gW W h a := by
  simp only [gW, Scheme.germToFunctionField]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]

theorem gam_eq {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → X.Opens)
    (hne : ∀ i, (U i : Set X).Nonempty) (J : Finset ι) (hJ : J.Nonempty) :
    gam U hne J hJ = gW (J.inf U) (inf_nonempty U hne J hJ) := rfl

theorem gW_kap (f : X ⟶ Spec (.of K)) (W : X.Opens) (h : (W : Set X).Nonempty) (c : K) :
    gW W h (kap f W c) = kapF f c := by
  have : kap f W c = X.presheaf.map (homOfLE le_top).op (kap f ⊤ c) := by
    change _ = (((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ (⊤ : X.Opens) (by exact le_top)) ≫
      X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op) c
    simp only [kap, Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp]
    rfl
  rw [this]
  simp only [gW, kapF, RingHom.comp_apply, Scheme.germToFunctionField]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]

theorem kap_finiteType (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] {V : X.Opens}
    (hV : IsAffineOpen V) : (kap f V).FiniteType := by
  have h1 := HasRingHomProperty.appLE @LocallyOfFiniteType f ‹_› ⟨⊤, isAffineOpen_top _⟩
    ⟨V, hV⟩ le_top
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv).hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.surjective
  exact h1.comp h2

theorem exists_gens (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] {V : X.Opens}
    (hV : IsAffineOpen V) : ∃ s : Finset Γ(X, V), ∀ x : Γ(X, V),
      x ∈ Subring.closure (Set.range (kap f V) ∪ (s : Set Γ(X, V))) := by
  have h := kap_finiteType f hV
  letI := (kap f V).toAlgebra
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType K Γ(X, V) from h).out
  refine ⟨s, fun x => ?_⟩
  have hx : x ∈ Algebra.adjoin K (s : Set Γ(X, V)) := by rw [hs]; trivial
  rw [← Subalgebra.mem_toSubring, Algebra.adjoin_eq_ring_closure] at hx
  exact hx

/-- Germs of sections on `W` lie in the ring generated by `G` and constants. -/
def germOK (f : X ⟶ Spec (.of K)) (W : X.Opens) (G : Set X.functionField) : Prop :=
  ∀ (h : (W : Set X).Nonempty) (x : Γ(X, W)),
    gW W h x ∈ Subring.closure (G ∪ Set.range (kapF f))

theorem germOK_mono {f : X ⟶ Spec (.of K)} {W : X.Opens} {G G' : Set X.functionField}
    (hG : G ⊆ G') (h : germOK f W G) : germOK f W G' :=
  fun hW x => Subring.closure_mono (Set.union_subset_union_left _ hG) (h hW x)

theorem germOK_gens (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] {V : X.Opens}
    (hV : IsAffineOpen V) (hne : (V : Set X).Nonempty) :
    ∃ s : Finset Γ(X, V), germOK f V ((gW V hne) '' (s : Set Γ(X, V))) := by
  obtain ⟨s, hs⟩ := exists_gens f hV
  refine ⟨s, fun h x => ?_⟩
  have := mem_closure_image (gW V h) (hs x)
  refine (Subring.closure_le.mpr ?_) this
  rintro _ ⟨y, hy | hy, rfl⟩
  · obtain ⟨c, rfl⟩ := hy
    rw [gW_kap]
    exact Subring.subset_closure (Or.inr ⟨c, rfl⟩)
  · exact Subring.subset_closure (Or.inl ⟨y, hy, rfl⟩)

theorem germOK_inf (f : X ⟶ Spec (.of K)) [IsSeparated f] {U' V' : X.Opens}
    (hU : IsAffineOpen U') (hV : IsAffineOpen V') {G1 G2 : Set X.functionField}
    (h1 : germOK f U' G1) (h2 : germOK f V' G2) : germOK f (U' ⊓ V') (G1 ∪ G2) := by
  intro h x
  have := mem_closure_image (gW _ h) (sep_gen f hU hV x)
  refine (Subring.closure_le.mpr ?_) this
  rintro _ ⟨y, ⟨a, rfl⟩ | ⟨a, rfl⟩, rfl⟩
  · have e := gW_res (inf_le_left : U' ⊓ V' ≤ U') (h.mono inf_le_left) h a
    erw [e]
    exact Subring.closure_mono (Set.union_subset_union_left _ Set.subset_union_left) (h1 _ a)
  · have e := gW_res (inf_le_right : U' ⊓ V' ≤ V') (h.mono inf_le_right) h a
    erw [e]
    exact Subring.closure_mono (Set.union_subset_union_left _ Set.subset_union_right) (h2 _ a)

theorem germOK_finset (f : X ⟶ Spec (.of K)) [IsSeparated f] {ι : Type} [DecidableEq ι]
    (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (S : ι → Set X.functionField)
    (hS : ∀ i, germOK f (({i} : Finset ι).inf U) (S i)) {J : Finset ι} (hJ : J.Nonempty) :
    germOK f (J.inf U) (⋃ i ∈ J, S i) := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine germOK_mono ?_ (hS a)
    intro y hy
    simp only [Set.mem_iUnion, Finset.mem_singleton]
    exact ⟨a, rfl, hy⟩
  | cons a s ha hs ih =>
    rw [Finset.inf_cons]
    have ha' := hS a
    rw [Finset.inf_singleton] at ha'
    refine germOK_mono ?_ (germOK_inf f (hU a) (affine_finset_inf f U hU s hs) ha' ih)
    intro y hy
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_cons] at hy ⊢
    rcases hy with hy | ⟨i, hi, hy⟩
    · exact ⟨a, Or.inl rfl, hy⟩
    · exact ⟨i, Or.inr hi, hy⟩

theorem pair_cover {V W : X.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W) (hWV : W ≤ V) :
    ∃ H : Finset Γ(X, V), (∀ h ∈ H, (X.basicOpen h : Set X).Nonempty ∧ X.basicOpen h ≤ W) ∧
      Ideal.span ((X.presheaf.map (homOfLE hWV).op).hom '' (H : Set Γ(X, V))) = ⊤ := by
  classical
  have key : ∀ x ∈ (W : Set X), ∃ g : Γ(X, V), X.basicOpen g ≤ W ∧ x ∈ X.basicOpen g :=
    fun x hx => hV.exists_basicOpen_le ⟨x, hx⟩ (hWV hx)
  choose! g hg1 hg2 using key
  obtain ⟨t, ht, hcov⟩ := hW.isCompact.elim_nhds_subcover
    (fun x => (X.basicOpen (g x) : Set X))
    (fun x hx => (X.basicOpen (g x)).isOpen.mem_nhds (hg2 x hx))
  refine ⟨t.image g, ?_, ?_⟩
  · intro h hh
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
    exact ⟨⟨x, hg2 x (ht x hx)⟩, hg1 x (ht x hx)⟩
  · rw [← hW.self_le_iSup_basicOpen_iff]
    intro y hy
    have := hcov hy
    simp only [Set.mem_iUnion] at this
    obtain ⟨x, hx, hyx⟩ := this
    rw [TopologicalSpace.Opens.mem_iSup]
    refine ⟨⟨X.presheaf.map (homOfLE hWV).op (g x),
      ⟨g x, Finset.mem_coe.mpr (Finset.mem_image_of_mem g hx), rfl⟩⟩, ?_⟩
    change y ∈ X.basicOpen (X.presheaf.map (homOfLE hWV).op (g x))
    rw [Scheme.basicOpen_res]
    exact ⟨hy, hyx⟩

theorem loc_step {V W : X.Opens} (hV : IsAffineOpen V) (hWV : W ≤ V) (h : Γ(X, V))
    (hhW : X.basicOpen h ≤ W) (hne : (X.basicOpen h : Set X).Nonempty)
    (hVne : (V : Set X).Nonempty) (hWne : (W : Set X).Nonempty) (d : Γ(X, W)) :
    ∃ (n : ℕ) (y : Γ(X, V)), gW V hVne h ^ n * gW W hWne d = gW V hVne y := by
  obtain ⟨n, y, hy⟩ := exists_eq_pow_mul_of_isAffineOpen X V hV h
    (X.presheaf.map (homOfLE hhW).op d)
  refine ⟨n, y, ?_⟩
  have := congrArg (gW _ hne) hy
  rw [map_mul, map_pow] at this
  simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict] at this
  rw [gW_res, gW_res, gW_res] at this
  exact this.symm

end KGeo

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite AlgebraicGeometry

section GlueNE

variable {R F : Type} [CommRing R] [Field F] [Algebra R F]
variable {ι : Type} [DecidableEq ι]

variable (R) in
/-- The gluing hypotheses, required only for nonempty `J`. -/
structure GlueHypNE (S : ι → Finset F) where
  fs : Finset ι → Finset ι → Finset F
  mem : ∀ J J', J.Nonempty → J ⊆ J' → ∀ f ∈ fs J J', f ∈ chart (R := R) S J
  ne : ∀ J J' : Finset ι, ∀ f ∈ fs J J', f ≠ 0
  span : ∀ J J', J.Nonempty → J ⊆ J' → ∃ c : F → F,
    (∀ f ∈ fs J J', c f ∈ chart (R := R) S J') ∧ ∑ f ∈ fs J J', c f * f = 1
  loc : ∀ J J', J.Nonempty → J ⊆ J' → ∀ f ∈ fs J J', ∀ i ∈ J', ∀ s ∈ S i, ∃ n : ℕ,
    f ^ n * s ∈ chart (R := R) S J

theorem GlueHypNE.isOpenImmersion {S : ι → Finset F} (H : GlueHypNE R S) {J J' : Finset ι}
    (hJ : J.Nonempty) (h : J ⊆ J') :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (chart_mono (R := R) S h)).toRingHom)) := by
  refine isOpenImmersion_inclusion _ (H.fs J J') (H.mem J J' hJ h) (H.ne J J')
    (H.span J J' hJ h) (fun f hf d hd => ?_)
  have : chart (R := R) S J' ≤ awaySub (chart S J) f (H.mem J J' hJ h f hf) := by
    rw [chart, Algebra.adjoin_le_iff]
    intro s hs
    obtain ⟨i, hi, hs⟩ := Set.mem_iUnion₂.mp hs
    exact H.loc J J' hJ h f hf i hi s hs
  exact this hd

end GlueNE

section KMain

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pair_exists (f : X ⟶ Spec (.of K)) [IsSeparated f] (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hne : ∀ i, (U i : Set X).Nonempty)
    (S : ι → Finset X.functionField)
    (hS1 : ∀ i, ∀ s ∈ S i, s ∈ (gam U hne {i} (Finset.singleton_nonempty i)).range)
    (hS2 : ∀ J : Finset ι, J.Nonempty → germOK f (J.inf U) (⋃ i ∈ J, (S i : Set _)))
    {J J' : Finset ι} (hJ : J.Nonempty) (hJ' : J'.Nonempty) (hJJ' : J ⊆ J') :
    ∃ (fs : Finset X.functionField) (c : X.functionField → X.functionField)
      (n : X.functionField → X.functionField → ℕ),
      (∀ g ∈ fs, g ∈ Subring.closure ((⋃ i ∈ J, (S i : Set _)) ∪ Set.range (kapF f))) ∧
      (∀ g ∈ fs, g ≠ 0) ∧
      (∀ g ∈ fs, c g ∈ Subring.closure ((⋃ i ∈ J', (S i : Set _)) ∪ Set.range (kapF f))) ∧
      (∑ g ∈ fs, c g * g = 1) ∧
      (∀ g ∈ fs, ∀ i ∈ J', ∀ s ∈ S i,
        g ^ n g s * s ∈ Subring.closure ((⋃ i ∈ J, (S i : Set _)) ∪ Set.range (kapF f))) := by
  classical
  have hV := affine_finset_inf f U hU J hJ
  have hW := affine_finset_inf f U hU J' hJ'
  have hWV : J'.inf U ≤ J.inf U := Finset.inf_mono hJJ'
  obtain ⟨H, hH1, hH2⟩ := pair_cover hV hW hWV
  obtain ⟨c, hc1, hc2⟩ := span_transfer (X.presheaf.map (homOfLE hWV).op).hom
    (gam U hne J hJ) (gam U hne J' hJ') (fun a => gam_res U hne hJ hJ' hJJ' a)
    (gam_injective U hne J hJ) H hH2
  have hloc : ∀ g ∈ H.image (gam U hne J hJ), ∀ s, (∃ i ∈ J', s ∈ S i) → ∃ m : ℕ,
      g ^ m * s ∈ Subring.closure ((⋃ i ∈ J, (S i : Set _)) ∪ Set.range (kapF f)) := by
    rintro g hg s ⟨i, hi, hs⟩
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨t, rfl⟩ := hS1 i s hs
    have hi' : {i} ⊆ J' := Finset.singleton_subset_iff.mpr hi
    rw [← gam_res U hne (Finset.singleton_nonempty i) hJ' hi' t]
    obtain ⟨m, y, hy⟩ := loc_step hV hWV h (hH1 h hh).2 (hH1 h hh).1
      (inf_nonempty U hne J hJ) (inf_nonempty U hne J' hJ')
      (X.presheaf.map (homOfLE (Finset.inf_mono hi')).op t)
    refine ⟨m, ?_⟩
    rw [gam_eq, gam_eq, hy]
    exact hS2 J hJ (inf_nonempty U hne J hJ) y
  choose! n hn using hloc
  refine ⟨H.image (gam U hne J hJ), c, n, ?_, ?_, ?_, hc2, ?_⟩
  · intro g hg
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
    exact hS2 J hJ (inf_nonempty U hne J hJ) h
  · intro g hg h0
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
    have : h = 0 := gam_injective U hne J hJ (by rw [h0, map_zero])
    subst this
    have := (hH1 0 hh).1
    rw [Scheme.basicOpen_zero] at this
    simp at this
  · intro g hg
    obtain ⟨y, hy⟩ := hc1 g hg
    rw [← hy]
    exact hS2 J' hJ' (inf_nonempty U hne J' hJ') y
  · intro g hg i hi s hs
    exact hn g hg s ⟨i, hi, hs⟩

end KMain

section Assemble

variable {K F : Type} [Field K] [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem assemble (φ : K →+* F) (S : ι → Finset F)
    (hp : ∀ J J' : Finset ι, ∃ (fs : Finset F) (c : F → F) (n : F → F → ℕ),
      (J.Nonempty ∧ J ⊆ J' →
        (∀ g ∈ fs, g ∈ Subring.closure ((⋃ i ∈ J, (S i : Set F)) ∪ Set.range φ)) ∧
        (∀ g ∈ fs, c g ∈ Subring.closure ((⋃ i ∈ J', (S i : Set F)) ∪ Set.range φ)) ∧
        (∑ g ∈ fs, c g * g = 1) ∧
        (∀ g ∈ fs, ∀ i ∈ J', ∀ s ∈ S i,
          g ^ n g s * s ∈ Subring.closure ((⋃ i ∈ J, (S i : Set F)) ∪ Set.range φ))) ∧
      (∀ g ∈ fs, g ≠ 0)) :
    ∃ T : Finset K, ∀ (R : Type) [CommRing R] (κ : R →+* K), (∀ t ∈ T, t ∈ Set.range κ) →
      letI := (φ.comp κ).toAlgebra; Nonempty (GlueHypNE R S) := by
  classical
  choose fs c n hfs hne0 using hp
  let G : Finset ι → Set F := fun J => ⋃ i ∈ J, (S i : Set F)
  let P : Finset (Finset ι × Finset ι) :=
    Finset.univ.filter (fun p : Finset ι × Finset ι => p.1.Nonempty ∧ p.1 ⊆ p.2)
  let O : Finset (F × Set F) :=
    P.biUnion (fun p => ((fs p.1 p.2).image (fun g => (g, G p.1)) ∪
        (fs p.1 p.2).image (fun g => (c p.1 p.2 g, G p.2))) ∪
        (fs p.1 p.2).biUnion (fun g => p.2.biUnion (fun i =>
          (S i).image (fun t => (g ^ n p.1 p.2 g t * t, G p.1)))))
  have hO : ∀ o ∈ O, o.1 ∈ Subring.closure (o.2 ∪ Set.range φ) := by
    intro o ho
    obtain ⟨⟨J, J'⟩, hp, ho⟩ := Finset.mem_biUnion.mp ho
    have hp' := (Finset.mem_filter.mp hp).2
    obtain ⟨h1, h2, -, h4⟩ := hfs J J' hp'
    rcases Finset.mem_union.mp ho with ho | ho
    · rcases Finset.mem_union.mp ho with ho | ho
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ho
        exact h1 g hg
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ho
        exact h2 g hg
    · obtain ⟨g, hg, ho⟩ := Finset.mem_biUnion.mp ho
      obtain ⟨i, hi, ho⟩ := Finset.mem_biUnion.mp ho
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ho
      exact h4 g hg i hi t ht
  obtain ⟨T, hT⟩ := finset_descent φ O hO
  have hmemO : ∀ J J' : Finset ι, J.Nonempty → J ⊆ J' →
      (∀ g ∈ fs J J', (g, G J) ∈ O) ∧ (∀ g ∈ fs J J', (c J J' g, G J') ∈ O) ∧
      (∀ g ∈ fs J J', ∀ i ∈ J', ∀ t ∈ S i, (g ^ n J J' g t * t, G J) ∈ O) := by
    intro J J' hJ h
    have hp : (J, J') ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ, h⟩
    refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg i hi t ht => ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨(J, J'), hp, Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))⟩
    · exact Finset.mem_biUnion.mpr ⟨(J, J'), hp, Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))⟩
    · exact Finset.mem_biUnion.mpr ⟨(J, J'), hp, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_biUnion.mpr ⟨i, hi,
          Finset.mem_image_of_mem _ ht⟩⟩)⟩
  clear_value O P
  refine ⟨T, fun R _ κ hκ => ?_⟩
  letI := (φ.comp κ).toAlgebra
  have hfin : ∀ (J : Finset ι) {x : F},
      x ∈ Subring.closure (G J ∪ φ '' (T : Set K)) → x ∈ chart (R := R) S J :=
    fun J x hx => closure_le_adjoin φ κ (fun r => rfl) (G J) T hκ hx
  refine ⟨{ fs := fs, mem := ?_, ne := hne0, span := ?_, loc := ?_ }⟩
  · intro J J' hJ h g hg
    exact hfin J (hT (g, G J) ((hmemO J J' hJ h).1 g hg))
  · intro J J' hJ h
    exact ⟨c J J', fun g hg => hfin J' (hT (c J J' g, G J') ((hmemO J J' hJ h).2.1 g hg)),
      (hfs J J' ⟨hJ, h⟩).2.2.1⟩
  · intro J J' hJ h g hg i hi t ht
    exact ⟨n J J' g t, hfin J (hT (g ^ n J J' g t * t, G J) ((hmemO J J' hJ h).2.2 g hg i hi t ht))⟩

end Assemble

section KFinal

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_glueOK (f : X ⟶ Spec (.of K)) [IsSeparated f] [LocallyOfFiniteType f]
    (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hne : ∀ i, (U i : Set X).Nonempty) :
    ∃ (S : ι → Finset X.functionField) (T : Finset K),
      (∀ i, ∀ s ∈ S i, s ∈ (gam U hne {i} (Finset.singleton_nonempty i)).range) ∧
      (∀ (J : Finset ι) (hJ : J.Nonempty) (x : Γ(X, J.inf U)), gam U hne J hJ x ∈
        Subring.closure ((⋃ i ∈ J, (S i : Set X.functionField)) ∪ Set.range (kapF f))) ∧
      ∀ (R : Type) [CommRing R] (κ : R →+* K), (∀ t ∈ T, t ∈ Set.range κ) →
        letI := ((kapF f).comp κ).toAlgebra; Nonempty (GlueHypNE R S) := by
  classical
  have hg : ∀ i, ∃ s : Finset Γ(X, ({i} : Finset ι).inf U),
      germOK f _ (gam U hne {i} (Finset.singleton_nonempty i) '' (s : Set _)) := fun i =>
    germOK_gens f (affine_finset_inf f U hU {i} (Finset.singleton_nonempty i))
      (inf_nonempty U hne {i} (Finset.singleton_nonempty i))
  choose s hs using hg
  obtain ⟨S, hSdef⟩ : ∃ S : ι → Finset X.functionField,
      ∀ i, (S i : Set X.functionField) =
        gam U hne {i} (Finset.singleton_nonempty i) '' (s i : Set _) :=
    ⟨fun i => (s i).image (gam U hne {i} (Finset.singleton_nonempty i)),
      fun i => Finset.coe_image⟩
  have hS1 : ∀ i, ∀ t ∈ S i, t ∈ (gam U hne {i} (Finset.singleton_nonempty i)).range := by
    intro i t ht
    have ht' : t ∈ (S i : Set X.functionField) := ht
    rw [hSdef i] at ht'
    obtain ⟨a, -, rfl⟩ := ht'
    exact ⟨a, rfl⟩
  have hS2 : ∀ J : Finset ι, J.Nonempty → germOK f (J.inf U) (⋃ i ∈ J, (S i : Set _)) := by
    intro J hJ
    have hSi : ∀ i, germOK f (({i} : Finset ι).inf U) (S i : Set X.functionField) := by
      intro i
      rw [hSdef i]
      exact hs i
    exact germOK_finset (K := K) (X := X) f U hU
      (fun i => ((S i : Finset X.functionField) : Set X.functionField)) hSi hJ
  have hp : ∀ J J' : Finset ι, ∃ (fs : Finset X.functionField)
      (c : X.functionField → X.functionField) (n : X.functionField → X.functionField → ℕ),
      (J.Nonempty ∧ J ⊆ J' →
        (∀ g ∈ fs, g ∈ Subring.closure ((⋃ i ∈ J, (S i : Set _)) ∪ Set.range (kapF f))) ∧
        (∀ g ∈ fs, c g ∈ Subring.closure ((⋃ i ∈ J', (S i : Set _)) ∪ Set.range (kapF f))) ∧
        (∑ g ∈ fs, c g * g = 1) ∧
        (∀ g ∈ fs, ∀ i ∈ J', ∀ s ∈ S i,
          g ^ n g s * s ∈ Subring.closure ((⋃ i ∈ J, (S i : Set _)) ∪ Set.range (kapF f)))) ∧
      (∀ g ∈ fs, g ≠ 0) := by
    intro J J'
    by_cases h : J.Nonempty ∧ J ⊆ J'
    · obtain ⟨fs, c, n, h1, h2, h3, h4, h5⟩ :=
        pair_exists f U hU hne S hS1 hS2 h.1 (h.1.mono h.2) h.2
      exact ⟨fs, c, n, fun _ => ⟨h1, h3, h4, h5⟩, h2⟩
    · exact ⟨∅, 0, 0, fun h' => absurd h' h, by simp⟩
  obtain ⟨T, hT⟩ := assemble (kapF f) S hp
  exact ⟨S, T, hS1, fun J hJ x => hS2 J hJ (inf_nonempty U hne J hJ) x, hT⟩

end KFinal

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite

theorem hext_of_model {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [IsSeparated f]
    {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hne : ∀ i, (U i : Set X).Nonempty) (S : ι → Finset X.functionField)
    (R : Type) [CommRing R] (κ : R →+* K)
    [Algebra R X.functionField] (hAlg : algebraMap R X.functionField = (kapF f).comp κ)
    [GlueOK R S] (j : X ⟶ glued R S)
    (ρ : ∀ i, chart (R := R) S {i} →+* Γ(X, ({i} : Finset ι).inf U))
    (hρ : ∀ i c, gam U hne {i} (Finset.singleton_nonempty i) (ρ i c) = c)
    (hj : ∀ i, (affine_finset_inf f U hU {i} (Finset.singleton_nonempty i)).fromSpec ≫ j =
      Spec.map (CommRingCat.ofHom (ρ i)) ≫ ιc R S {i} (Finset.singleton_nonempty i))
    (hInt : ∀ (L : Type) [Field L] [Algebra K L] (O : ValuationSubring L),
      (∀ r, algebraMap K L (κ r) ∈ O) →
      ∀ x : Spec (.of L) ⟶ X, x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
      ∃ i, ∃ h : x ⁻¹ᵁ ({i} : Finset ι).inf U = ⊤, ∀ s (hs : s ∈ S i),
        (coord x _ h).hom (ρ i ⟨s, subset_chart S (Finset.mem_singleton_self i) hs⟩) ∈ O)
    {L : Type} [Field L] (O : ValuationSubring L) (κL : K →+* L)
    (x : Spec (.of L) ⟶ X) (hx : x ≫ f = Spec.map (CommRingCat.ofHom κL))
    (φ : R →+* O) (hφ : (algebraMap O L).comp φ = κL.comp κ) :
    ∃ l : Spec (.of O) ⟶ glued R S, Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l = x ≫ j ∧
      l ≫ toBase R S = Spec.map (CommRingCat.ofHom φ) := by
  letI : Algebra K L := κL.toAlgebra
  have hO : ∀ r, algebraMap K L (κ r) ∈ O := fun r => by
    change κL (κ r) ∈ O
    rw [← RingHom.comp_apply, ← hφ]
    exact (φ r).2
  obtain ⟨i, h, hk⟩ := hInt L O hO x hx
  have hi := Finset.singleton_nonempty i
  have hV := affine_finset_inf f U hU {i} hi
  have hx' := point_eq x hV h
  have hR : ∀ c, (coord x _ h).hom (kap f (({i} : Finset ι).inf U) c) = κL c := by
    have e : Spec.map (CommRingCat.ofHom (kap f (({i} : Finset ι).inf U)) ≫ coord x _ h) =
        Spec.map (CommRingCat.ofHom κL) := by
      rw [Spec.map_comp, ← fromSpec_comp_eq f hV, ← Category.assoc, hx', hx]
    intro c
    exact congrArg (fun φ => φ.hom c) (Spec.map_injective e)
  have hρR : ∀ r, ρ i (algebraMap R _ r) = kap f (({i} : Finset ι).inf U) (κ r) := by
    intro r
    apply gam_injective U hne {i} hi
    rw [hρ, gam_kap]
    change algebraMap R X.functionField r = _
    rw [hAlg]; rfl
  have hmem : ∀ y : chart (R := R) S {i}, (coord x _ h).hom (ρ i y) ∈ O := by
    rintro ⟨y, hy⟩
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨m, hm, hz⟩ := Set.mem_iUnion₂.mp hz
      rw [Finset.mem_singleton.mp hm] at hz
      exact hk z hz
    | algebraMap r =>
      have e := hρR r
      change (coord x _ h).hom (ρ i (algebraMap R _ r)) ∈ O
      rw [e, hR]; exact hO r
    | add y z hy hz ihy ihz =>
      have e : (⟨y + z, Subalgebra.add_mem _ hy hz⟩ : chart (R := R) S {i}) =
        ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add, map_add]; exact add_mem ihy ihz
    | mul y z hy hz ihy ihz =>
      have e : (⟨y * z, Subalgebra.mul_mem _ hy hz⟩ : chart (R := R) S {i}) =
        ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul, map_mul]; exact mul_mem ihy ihz
  let ψ : chart (R := R) S {i} →+* O := ((coord x _ h).hom.comp (ρ i)).codRestrict O hmem
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ ιc R S {i} hi, ?_, ?_⟩
  · rw [← Category.assoc, specMap_comp', ← hx', Category.assoc, hj, ← Category.assoc,
      ← Spec.map_comp]
    rfl
  · rw [Category.assoc, ιc_toBase, specMap_comp']
    congr 2
    ext r
    change (coord x _ h).hom (ρ i (algebraMap R _ r)) = algebraMap O L (φ r)
    rw [hρR, hR, ← RingHom.comp_apply (algebraMap O L) φ, hφ]
    rfl

end AbelianBadPlaces

namespace AbelianBadPlaces

section NumberTheory

variable {K : Type} [Field K] [NumberField K]

theorem exists_away_model (T : Finset K) :
    ∃ (a : NumberField.RingOfIntegers K) (_ : a ≠ 0) (κ : Localization.Away a →+* K),
      (∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K)) ∧ Function.Injective κ ∧
      (∀ x : K, ∃ r s : Localization.Away a, s ≠ 0 ∧ κ s * x = κ r) ∧
      (∀ t ∈ T, t ∈ Set.range κ) := by
  classical
  let A := NumberField.RingOfIntegers K
  have hdiv : ∀ t : K, ∃ x d : A, d ≠ 0 ∧ algebraMap A K x / algebraMap A K d = t := by
    intro t
    obtain ⟨x, d, hd, e⟩ := IsFractionRing.div_surjective (A := A) t
    exact ⟨x, d, nonZeroDivisors.ne_zero hd, e⟩
  choose xn dn hdn hxd using hdiv
  let a : A := ∏ t ∈ T, dn t
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => hdn t
  have hinjA : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hu : IsUnit (algebraMap A K a) :=
    (map_ne_zero_iff _ hinjA).mpr ha |>.isUnit
  let κ : Localization.Away a →+* K := IsLocalization.Away.lift a hu
  have hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K) := fun z =>
    IsLocalization.lift_eq _ z
  have hinj : Function.Injective κ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) x
    have e := congrArg κ (IsLocalization.mk'_spec (Localization.Away a) y s)
    rw [map_mul, hx, zero_mul, hι] at e
    have hy : y = 0 := hinjA (by rw [map_zero]; exact e.symm)
    change IsLocalization.mk' (Localization.Away a) y s = 0
    rw [hy, IsLocalization.mk'_zero]
  refine ⟨a, ha, κ, hι, hinj, ?_, ?_⟩
  · intro t
    refine ⟨algebraMap A _ (xn t), algebraMap A _ (dn t), ?_, ?_⟩
    · intro h0
      apply hdn t
      apply hinjA
      have := congrArg κ h0
      rw [hι, map_zero] at this
      rw [map_zero]; exact this
    · rw [hι, hι]
      have h0 : algebraMap A K (dn t) ≠ 0 := (map_ne_zero_iff _ hinjA).mpr (hdn t)
      have e := hxd t
      rw [div_eq_iff h0] at e
      change algebraMap A K (dn t) * t = algebraMap A K (xn t)
      rw [e]; ring
  · intro t ht
    have hdvd : dn t ∣ a := Finset.dvd_prod_of_mem _ ht
    have hunit : IsUnit (algebraMap A (Localization.Away a) (dn t)) :=
      isUnit_of_dvd_unit (map_dvd _ hdvd) (IsLocalization.Away.algebraMap_isUnit a)
    refine ⟨algebraMap A _ (xn t) * ↑hunit.unit⁻¹, ?_⟩
    have h1 : κ (algebraMap A _ (dn t)) * κ (↑hunit.unit⁻¹) = 1 := by
      rw [← map_mul, IsUnit.mul_val_inv, map_one]
    have h2 : κ (↑hunit.unit⁻¹) = (algebraMap A K (dn t))⁻¹ := by
      have h3 := eq_inv_of_mul_eq_one_right h1
      rw [hι] at h3
      exact h3
    calc κ (algebraMap A _ (xn t) * ↑hunit.unit⁻¹)
        = algebraMap A K (xn t) * (algebraMap A K (dn t))⁻¹ := by rw [map_mul, h2, hι]
      _ = t := by rw [← div_eq_mul_inv]; exact hxd t

end NumberTheory

end AbelianBadPlaces

namespace AbelianBadPlaces

theorem exists_affine_cover (X : Scheme.{0}) [CompactSpace X] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : ι → X.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ (∀ i, (U i : Set X).Nonempty) ∧ (∀ p : X, ∃ i, p ∈ U i) := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun V : X.affineOpens => ((V : X.Opens) : Set X)) (fun V => (V : X.Opens).isOpen)
    (fun p _ => by
      obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp ((iSup_affineOpens_eq_top X).ge (Set.mem_univ p))
      exact Set.mem_iUnion.mpr ⟨V, hV⟩)
  let s := t.filter (fun V : X.affineOpens => ((V : X.Opens) : Set X).Nonempty)
  refine ⟨s, inferInstance, inferInstance, fun V => (V.1 : X.Opens), fun V => V.1.2,
    fun V => (Finset.mem_filter.mp V.2).2, fun p => ?_⟩
  obtain ⟨V, hV, hp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  exact ⟨⟨V, Finset.mem_filter.mpr ⟨hV, p, hp⟩⟩, hp⟩

end AbelianBadPlaces

namespace AbelianBadPlaces

open MonoidalCategory CartesianMonoidalCategory MonObj

/-- The localization map `O_K[1/a] → O_K[1/(ab)]`. -/
noncomputable abbrev awayMap2 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]
    (a b : NumberField.RingOfIntegers K) : Localization.Away a →+* Localization.Away (a * b) :=
  IsLocalization.Away.awayToAwayRight (S := Localization.Away a) (P := Localization.Away (a * b)) a b

theorem goodModel_of_descent (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (A : Grp (Over (Spec (.of K)))) (a : NumberField.RingOfIntegers K) (ha : a ≠ 0)
    (κ : Localization.Away a →+* K)
    (hι : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K))
    (G0 : Scheme.{0}) (gh : G0 ⟶ Spec (.of (Localization.Away a)))
    [IsSeparated gh] [LocallyOfFiniteType gh] (j : A.X.left ⟶ G0)
    (hpb : IsPullback j A.X.hom gh (Spec.map (CommRingCat.ofHom κ)))
    (hext0 : ∀ {L : Type} [Field L] (O : ValuationSubring L) (κL : K →+* L)
      (x : Spec (.of L) ⟶ A.X.left) (_ : x ≫ A.X.hom = Spec.map (CommRingCat.ofHom κL))
      (φ : Localization.Away a →+* O) (_ : (algebraMap O L).comp φ = κL.comp κ),
      ∃ l : Spec (.of O) ⟶ G0, Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l = x ≫ j ∧
        l ≫ gh = Spec.map (CommRingCat.ofHom φ))
    (b : NumberField.RingOfIntegers K) (hb : b ≠ 0)
    (G : Over (Spec (.of (Localization.Away (a * b))))) [GrpObj G] [IsCommMonObj G]
    (κ' : Localization.Away (a * b) →+* K) (ρ : G.left ⟶ G0) (j' : A.X.left ⟶ G.left)
    (hι' : ∀ z, κ' (algebraMap (NumberField.RingOfIntegers K) (Localization.Away (a * b)) z) = (z : K))
    (hpbρ : IsPullback ρ G.hom gh (Spec.map (CommRingCat.ofHom (awayMap2 a b))))
    (hjρ : j' ≫ ρ = j) (hj' : j' ≫ G.hom = A.X.hom ≫ Spec.map (CommRingCat.ofHom κ'))
    (hmul : ∀ {T : Over (Spec (.of K))} (x y : T ⟶ A.X)
        (h : (x.left ≫ j') ≫ G.hom = (y.left ≫ j') ≫ G.hom),
        (x * y).left ≫ j' = pullback.lift (x.left ≫ j') (y.left ≫ j') h ≫ μ[G].left)
    (hone : ∀ {T : Over (Spec (.of K))},
        (1 : T ⟶ A.X).left ≫ j' = T.hom ≫ Spec.map (CommRingCat.ofHom κ') ≫ η[G].left) :
    Nonempty (GoodModel K A) := by
  have hsep : IsSeparated G.hom := MorphismProperty.of_isPullback hpbρ inferInstance
  have hlft : LocallyOfFiniteType G.hom := MorphismProperty.of_isPullback hpbρ inferInstance
  have hκκ : κ'.comp (awayMap2 a b) = κ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext z
    simp only [RingHom.comp_apply]
    rw [awayMap2, IsLocalization.Away.awayToAwayRight_eq, hι', hι]
  refine ⟨@GoodModel.mk K _ A (a * b) (mul_ne_zero ha hb) G _ _ hsep hlft κ' hι' j' hj' ?_
    hmul hone ?_⟩
  · intro T x y hxy hj
    apply hpb.hom_ext
    · rw [← hjρ, ← Category.assoc, hj, Category.assoc]
    · exact hxy
  · intro L _ O κL x hx φ hφ
    obtain ⟨l0, hl0, hl0'⟩ := hext0 O κL x hx (φ.comp (awayMap2 a b)) (by
      rw [← RingHom.comp_assoc, hφ, RingHom.comp_assoc, hκκ])
    refine ⟨hpbρ.lift l0 (Spec.map (CommRingCat.ofHom φ)) ?_, ?_, hpbρ.lift_snd _ _ _⟩
    · rw [hl0', ← Spec.map_comp]; rfl
    · apply hpbρ.hom_ext
      · rw [Category.assoc, hpbρ.lift_fst, hl0, ← hjρ, Category.assoc]
      · rw [Category.assoc, hpbρ.lift_snd, Category.assoc, hj', ← Category.assoc, hx,
          ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hφ]

end AbelianBadPlaces
namespace AbelianBadPlaces

open CategoryTheory Limits Opposite

section PMap

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → X.Opens)
variable (hne : ∀ i, (U i : Set X).Nonempty) {S : ι → Finset X.functionField}
variable {R : Type} [CommRing R] [Algebra R X.functionField]

theorem chart_mem_range_gam (f : X ⟶ Spec (.of K))
    (hS : ∀ i, ∀ s ∈ S i, s ∈ (gam U hne {i} (Finset.singleton_nonempty i)).range)
    (κ : R →+* K) (hAlg : algebraMap R X.functionField = (kapF f).comp κ)
    (J : Finset ι) (hJ : J.Nonempty) (c : chart (R := R) S J) :
    (c : X.functionField) ∈ (gam U hne J hJ).range := by
  obtain ⟨c, hc⟩ := c
  change c ∈ (gam U hne J hJ).range
  induction hc using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨a, ha⟩ := hS i z hz
    refine ⟨X.presheaf.map (homOfLE (Finset.inf_mono
      (Finset.singleton_subset_iff.mpr hi))).op a, ?_⟩
    rw [gam_res U hne (Finset.singleton_nonempty i) hJ (Finset.singleton_subset_iff.mpr hi)]
    exact ha
  | algebraMap r =>
    refine ⟨kap f (J.inf U) (κ r), ?_⟩
    rw [gam_kap, hAlg]; rfl
  | add y z _ _ hy hz => exact Subring.add_mem _ hy hz
  | mul y z _ _ hy hz => exact Subring.mul_mem _ hy hz

/-- The chart ring as a subring of sections. -/
noncomputable def rho (f : X ⟶ Spec (.of K))
    (hS : ∀ i, ∀ s ∈ S i, s ∈ (gam U hne {i} (Finset.singleton_nonempty i)).range)
    (κ : R →+* K) (hAlg : algebraMap R X.functionField = (kapF f).comp κ)
    (J : Finset ι) (hJ : J.Nonempty) : chart (R := R) S J →+* Γ(X, J.inf U) :=
  (RingEquiv.ofBijective (gam U hne J hJ).rangeRestrict
    ⟨fun a b hab => gam_injective U hne J hJ (congrArg Subtype.val hab),
      RingHom.rangeRestrict_surjective _⟩).symm.toRingHom.comp
    ((chart (R := R) S J).val.toRingHom.codRestrict _
      (chart_mem_range_gam U hne f hS κ hAlg J hJ))

variable (f : X ⟶ Spec (.of K))
    (hS : ∀ i, ∀ s ∈ S i, s ∈ (gam U hne {i} (Finset.singleton_nonempty i)).range)
    (κ : R →+* K) (hAlg : algebraMap R X.functionField = (kapF f).comp κ)

theorem gam_rho (J : Finset ι) (hJ : J.Nonempty) (c : chart (R := R) S J) :
    gam U hne J hJ (rho U hne f hS κ hAlg J hJ c) = c := by
  let e := RingEquiv.ofBijective (gam U hne J hJ).rangeRestrict
    ⟨fun a b hab => gam_injective U hne J hJ (congrArg Subtype.val hab),
      RingHom.rangeRestrict_surjective _⟩
  change ((e (e.symm _)) : X.functionField) = c
  rw [RingEquiv.apply_symm_apply]; rfl

theorem rho_alg (J : Finset ι) (hJ : J.Nonempty) :
    (rho U hne f hS κ hAlg J hJ).comp (algebraMap R (chart (R := R) S J)) =
      (kap f (J.inf U)).comp κ := by
  ext r
  apply gam_injective U hne J hJ
  simp only [RingHom.comp_apply]
  rw [gam_rho, gam_kap, ← RingHom.comp_apply, ← hAlg]
  rfl

theorem rho_res {J J' : Finset ι} (hJ : J.Nonempty) (hJ' : J'.Nonempty) (h : J ⊆ J') :
    (X.presheaf.map (homOfLE (Finset.inf_mono h)).op).hom.comp (rho U hne f hS κ hAlg J hJ) =
      (rho U hne f hS κ hAlg J' hJ').comp (incl (R := R) (S := S) h) := by
  ext c
  apply gam_injective U hne J' hJ'
  simp only [RingHom.comp_apply]
  rw [gam_res U hne hJ hJ' h, gam_rho, gam_rho]
  rfl

variable [IsSeparated f] (hU : ∀ i, IsAffineOpen (U i)) [GlueOK R S]

/-- The model map on a finite intersection of charts. -/
noncomputable def jJ (J : Finset ι) (hJ : J.Nonempty) : (J.inf U).toScheme ⟶ glued R S :=
  (affine_finset_inf f U hU J hJ).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (rho U hne f hS κ hAlg J hJ)) ≫ ιc R S J hJ

theorem jJ_res {J J' : Finset ι} (hJ : J.Nonempty) (hJ' : J'.Nonempty) (h : J ⊆ J') :
    X.homOfLE (Finset.inf_mono h) ≫ jJ U hne f hS κ hAlg hU J hJ =
      jJ U hne f hS κ hAlg hU J' hJ' := by
  have hA := affine_finset_inf f U hU J hJ
  have hA' := affine_finset_inf f U hU J' hJ'
  have e1 : X.homOfLE (Finset.inf_mono h) ≫ (affine_finset_inf f U hU J hJ).isoSpec.hom =
      (affine_finset_inf f U hU J' hJ').isoSpec.hom ≫
        Spec.map (X.presheaf.map (homOfLE (Finset.inf_mono h)).op) := by
    rw [← cancel_mono (affine_finset_inf f U hU J hJ).fromSpec]
    simp only [Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec, Scheme.homOfLE_ι]
    rw [IsAffineOpen.map_fromSpec (affine_finset_inf f U hU J hJ) (affine_finset_inf f U hU J' hJ'),
      IsAffineOpen.isoSpec_hom_fromSpec]
  simp only [jJ]
  rw [← Category.assoc, e1, Category.assoc, ι_eq_map_ι hJ hJ' h, ← Category.assoc
    (Spec.map (X.presheaf.map _)), ← CommRingCat.ofHom_hom (X.presheaf.map _),
    specMap_comp', rho_res U hne f hS κ hAlg hJ hJ' h, ← specMap_comp', Category.assoc]

theorem jJ_compat {J J' : Finset ι} (hJ : J.Nonempty) (hJ' : J'.Nonempty) {W : X.Opens}
    (h1 : W ≤ J.inf U) (h2 : W ≤ J'.inf U) :
    X.homOfLE h1 ≫ jJ U hne f hS κ hAlg hU J hJ = X.homOfLE h2 ≫ jJ U hne f hS κ hAlg hU J' hJ' := by
  have h3 : W ≤ (J ∪ J').inf U := by rw [Finset.inf_union]; exact le_inf h1 h2
  have hU' : (J ∪ J').Nonempty := hJ.mono Finset.subset_union_left
  have e1 : X.homOfLE h1 = X.homOfLE h3 ≫ X.homOfLE (Finset.inf_mono
      (Finset.subset_union_left : J ⊆ J ∪ J')) := (Scheme.homOfLE_homOfLE _ _ _).symm
  have e2 : X.homOfLE h2 = X.homOfLE h3 ≫ X.homOfLE (Finset.inf_mono
      (Finset.subset_union_right : J' ⊆ J ∪ J')) := (Scheme.homOfLE_homOfLE _ _ _).symm
  rw [e1, e2, Category.assoc, Category.assoc,
    jJ_res U hne f hS κ hAlg hU hJ hU' Finset.subset_union_left,
    jJ_res U hne f hS κ hAlg hU hJ' hU' Finset.subset_union_right]

theorem jJ_glue (x y : ι) :
    pullback.fst (({x} : Finset ι).inf U).ι (({y} : Finset ι).inf U).ι ≫
      jJ U hne f hS κ hAlg hU {x} (Finset.singleton_nonempty x) =
    pullback.snd (({x} : Finset ι).inf U).ι (({y} : Finset ι).inf U).ι ≫
      jJ U hne f hS κ hAlg hU {y} (Finset.singleton_nonempty y) := by
  have H := isPullback_opens_inf (({x} : Finset ι).inf U) (({y} : Finset ι).inf U)
  have e1 := H.isoPullback_inv_fst
  have e2 := H.isoPullback_inv_snd
  erw [← e1, ← e2, Category.assoc, Category.assoc]
  congr 1
  exact jJ_compat U hne f hS κ hAlg hU _ _ _ _

theorem hcov_single (hcov : ⨆ i, U i = ⊤) : TopologicalSpace.IsOpenCover (fun i : ι => ({i} : Finset ι).inf U) := by
  change (⨆ i, ({i} : Finset ι).inf U) = ⊤
  simpa using hcov

/-- The glued model map. -/
noncomputable def jMap (hcov : ⨆ i, U i = ⊤) : X ⟶ glued R S :=
  (X.openCoverOfIsOpenCover _ (hcov_single U hcov)).glueMorphisms
    (fun i => jJ U hne f hS κ hAlg hU {i} (Finset.singleton_nonempty i)) (fun x y => jJ_glue U hne f hS κ hAlg hU x y)

theorem ι_jMap (hcov : ⨆ i, U i = ⊤) (J : Finset ι) (hJ : J.Nonempty) :
    (J.inf U).ι ≫ jMap U hne f hS κ hAlg hU hcov = jJ U hne f hS κ hAlg hU J hJ := by
  obtain ⟨i, hi⟩ := hJ
  have hsub : ({i} : Finset ι) ⊆ J := Finset.singleton_subset_iff.mpr hi
  rw [← X.homOfLE_ι (Finset.inf_mono hsub), Category.assoc]
  have := (X.openCoverOfIsOpenCover _ (hcov_single U hcov)).ι_glueMorphisms
    (fun i => jJ U hne f hS κ hAlg hU {i} (Finset.singleton_nonempty i)) (fun x y => jJ_glue U hne f hS κ hAlg hU x y) i
  erw [this]
  exact jJ_res U hne f hS κ hAlg hU _ _ hsub

theorem fromSpec_jMap (hcov : ⨆ i, U i = ⊤) (J : Finset ι) (hJ : J.Nonempty) :
    (affine_finset_inf f U hU J hJ).fromSpec ≫ jMap U hne f hS κ hAlg hU hcov =
      Spec.map (CommRingCat.ofHom (rho U hne f hS κ hAlg J hJ)) ≫ ιc R S J hJ := by
  rw [← IsAffineOpen.isoSpec_inv_ι, Category.assoc, ι_jMap, jJ, Iso.inv_hom_id_assoc]

theorem fromSpec_jMap_toBase (hcov : ⨆ i, U i = ⊤) (J : Finset ι) (hJ : J.Nonempty) :
    (affine_finset_inf f U hU J hJ).fromSpec ≫ jMap U hne f hS κ hAlg hU hcov ≫ toBase R S =
      (affine_finset_inf f U hU J hJ).fromSpec ≫ f ≫ Spec.map (CommRingCat.ofHom κ) := by
  rw [← Category.assoc, fromSpec_jMap U hne f hS κ hAlg hU hcov J hJ, Category.assoc, ιc_toBase, ← Category.assoc,
    fromSpec_comp_eq f (affine_finset_inf f U hU J hJ), specMap_comp', specMap_comp', rho_alg]

theorem jMap_toBase (hcov : ⨆ i, U i = ⊤) :
    jMap U hne f hS κ hAlg hU hcov ≫ toBase R S = f ≫ Spec.map (CommRingCat.ofHom κ) := by
  refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover _ (hcov_single U hcov)) _ _
    fun (i : ι) => ?_
  have hJ := Finset.singleton_nonempty i
  change (({i} : Finset ι).inf U).ι ≫ _ = (({i} : Finset ι).inf U).ι ≫ _
  refine (cancel_epi (affine_finset_inf f U hU {i} hJ).isoSpec.inv).mp ?_
  rw [IsAffineOpen.isoSpec_inv_ι_assoc, IsAffineOpen.isoSpec_inv_ι_assoc]
  exact fromSpec_jMap_toBase U hne f hS κ hAlg hU hcov {i} hJ

end PMap

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite

theorem range_fst_of_isPullback {P X Y Z : Scheme.{0}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (H : IsPullback fst snd f g) :
    Set.range fst = f ⁻¹' Set.range g := by
  rw [← Scheme.Pullback.range_fst]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨H.isoPullback.hom y, by rw [← Scheme.Hom.comp_apply, H.isoPullback_hom_fst]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨H.isoPullback.inv y, by rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_fst]⟩

section PMap2

variable {R F : Type} [CommRing R] [Field F] [Algebra R F]
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → Finset F} [GlueOK R S]

theorem mem_range_two (y : glued R S) {i k : ι}
    (hi : y ∈ Set.range (ιc R S {i} (Finset.singleton_nonempty i)))
    (hk : y ∈ Set.range (ιc R S {k} (Finset.singleton_nonempty k))) :
    y ∈ Set.range (ιc R S ({i} ∪ {k})
      ((Finset.singleton_nonempty i).mono Finset.subset_union_left)) := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, hb⟩ := hk
  have e : colimit.ι (schFunctor (R := R) S) (ix {i} (Finset.singleton_nonempty i)) a =
      colimit.ι (schFunctor (R := R) S) (ix {k} (Finset.singleton_nonempty k)) b := hb.symm
  obtain ⟨m, fi, fk, w, hw1, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff _).mp e
  have hsub : {i} ∪ {k} ⊆ m.unop.1 :=
    Finset.union_subset (leOfHom fi.unop) (leOfHom fk.unop)
  have hx : ιc R S {i} (Finset.singleton_nonempty i) a = colimit.ι (schFunctor (R := R) S) m w := by
    change colimit.ι (schFunctor (R := R) S) (ix {i} _) a = _
    rw [← hw1, ← Scheme.Hom.comp_apply, colimit.w]
  rw [hx]
  exact range_ι_subset (S := S) _ m.unop.2 hsub ⟨w, rfl⟩

end PMap2

section PMap3

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → X.Opens)
variable (hne : ∀ i, (U i : Set X).Nonempty) {S : ι → Finset X.functionField}
variable {R : Type} [CommRing R] [Algebra R X.functionField]
variable (f : X ⟶ Spec (.of K))
    (hS : ∀ i, ∀ s ∈ S i, s ∈ (gam U hne {i} (Finset.singleton_nonempty i)).range)
    (κ : R →+* K) (hAlg : algebraMap R X.functionField = (kapF f).comp κ)

theorem isLocalization_K (hκ : Function.Injective κ)
    (hfrac : ∀ x : K, ∃ r s : R, s ≠ 0 ∧ κ s * x = κ r) :
    letI : Algebra R K := κ.toAlgebra
    IsLocalization (nonZeroDivisors R) K := by
  letI : Algebra R K := κ.toAlgebra
  have : IsDomain R := hκ.isDomain κ
  have hnz : ∀ s : R, s ≠ 0 → s ∈ nonZeroDivisors R := fun s hs => mem_nonZeroDivisors_of_ne_zero hs
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have hy0 : y = 0 := hκ (by change κ y = κ 0; rw [map_zero]; exact h0)
    exact nonZeroDivisors.ne_zero hy hy0
  · intro z
    obtain ⟨r, s, hs, h⟩ := hfrac z
    refine ⟨(r, ⟨s, hnz s hs⟩), ?_⟩
    change z * κ s = κ r
    rw [mul_comm]; exact h
  · intro x y hxy
    exact ⟨1, by rw [hκ hxy]⟩

theorem isLocalization_sections (hκ : Function.Injective κ)
    (hfrac : ∀ x : K, ∃ r s : R, s ≠ 0 ∧ κ s * x = κ r)
    (J : Finset ι) (hJ : J.Nonempty)
    (hgenJ : ∀ x : Γ(X, J.inf U), gam U hne J hJ x ∈
        Subring.closure ((⋃ i ∈ J, (S i : Set X.functionField)) ∪ Set.range (kapF f))) :
    letI : Algebra (chart (R := R) S J) Γ(X, J.inf U) := (rho U hne f hS κ hAlg J hJ).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (chart (R := R) S J) (nonZeroDivisors R))
      Γ(X, J.inf U) := by
  letI : Algebra (chart (R := R) S J) Γ(X, J.inf U) := (rho U hne f hS κ hAlg J hJ).toAlgebra
  have : IsDomain R := hκ.isDomain κ
  have hcoe : ∀ m : R, ((algebraMap R (chart (R := R) S J) m : chart (R := R) S J) :
      X.functionField) = kapF f (κ m) := by
    intro m
    rw [← RingHom.comp_apply, ← hAlg]; rfl
  have hrm : ∀ m : R, rho U hne f hS κ hAlg J hJ (algebraMap R (chart (R := R) S J) m) =
      kap f (J.inf U) (κ m) := by
    intro m
    rw [← RingHom.comp_apply, rho_alg]; rfl
  have key : ∀ y ∈ Subring.closure ((⋃ i ∈ J, (S i : Set X.functionField)) ∪
      Set.range (kapF f)), ∃ m ∈ nonZeroDivisors R, ∃ c : chart (R := R) S J,
        kapF f (κ m) * y = c := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem b hb =>
      rcases hb with hb | ⟨k, rfl⟩
      · obtain ⟨i, hi, hb⟩ := Set.mem_iUnion₂.mp hb
        exact ⟨1, one_mem _, ⟨b, subset_chart S hi hb⟩, by rw [map_one, map_one, one_mul]⟩
      · obtain ⟨r, s, hs, h⟩ := hfrac k
        refine ⟨s, mem_nonZeroDivisors_of_ne_zero hs, algebraMap R (chart (R := R) S J) r, ?_⟩
        rw [← map_mul, h, hcoe]
    | zero => exact ⟨1, one_mem _, 0, by rw [mul_zero]; rfl⟩
    | one => exact ⟨1, one_mem _, 1, by rw [map_one, map_one, one_mul]; rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨m1, hm1, c1, h1⟩ := ha
      obtain ⟨m2, hm2, c2, h2⟩ := hb
      refine ⟨m1 * m2, mul_mem hm1 hm2, algebraMap R (chart (R := R) S J) m2 * c1 +
        algebraMap R (chart (R := R) S J) m1 * c2, ?_⟩
      push_cast
      rw [hAlg]
      simp only [RingHom.comp_apply]
      rw [← h1, ← h2, map_mul, map_mul]
      ring
    | neg a _ ha =>
      obtain ⟨m, hm, c, h⟩ := ha
      refine ⟨m, hm, -c, ?_⟩
      push_cast
      rw [mul_neg, h]
    | mul a b _ _ ha hb =>
      obtain ⟨m1, hm1, c1, h1⟩ := ha
      obtain ⟨m2, hm2, c2, h2⟩ := hb
      refine ⟨m1 * m2, mul_mem hm1 hm2, c1 * c2, ?_⟩
      push_cast
      rw [← h1, ← h2, map_mul, map_mul]
      ring
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, m, hm, rfl⟩
    change IsUnit (rho U hne f hS κ hAlg J hJ (algebraMap R (chart (R := R) S J) m))
    rw [hrm]
    have hm0 : κ m ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero hm (hκ (by rw [h0, map_zero]))
    exact (isUnit_iff_ne_zero.mpr hm0).map _
  · intro z
    obtain ⟨m, hm, c, hc⟩ := key _ (hgenJ z)
    refine ⟨(c, ⟨algebraMap R (chart (R := R) S J) m, m, hm, rfl⟩), ?_⟩
    change z * rho U hne f hS κ hAlg J hJ (algebraMap R (chart (R := R) S J) m) =
      rho U hne f hS κ hAlg J hJ c
    apply gam_injective U hne J hJ
    rw [map_mul, gam_rho, gam_rho, hcoe, mul_comm, hc]
  · intro x y hxy
    refine ⟨1, ?_⟩
    have := congrArg (gam U hne J hJ) hxy
    change gam U hne J hJ (rho U hne f hS κ hAlg J hJ x) =
      gam U hne J hJ (rho U hne f hS κ hAlg J hJ y) at this
    rw [gam_rho, gam_rho] at this
    rw [Subtype.ext this]

theorem isPullback_chart (hκ : Function.Injective κ)
    (hfrac : ∀ x : K, ∃ r s : R, s ≠ 0 ∧ κ s * x = κ r)
    (J : Finset ι) (hJ : J.Nonempty)
    (hgenJ : ∀ x : Γ(X, J.inf U), gam U hne J hJ x ∈
        Subring.closure ((⋃ i ∈ J, (S i : Set X.functionField)) ∪ Set.range (kapF f))) :
    IsPullback (Spec.map (CommRingCat.ofHom (rho U hne f hS κ hAlg J hJ)))
      (Spec.map (CommRingCat.ofHom (kap f (J.inf U))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (chart (R := R) S J))))
      (Spec.map (CommRingCat.ofHom κ)) := by
  letI : Algebra R K := κ.toAlgebra
  letI : Algebra (chart (R := R) S J) Γ(X, J.inf U) := (rho U hne f hS κ hAlg J hJ).toAlgebra
  letI : Algebra K Γ(X, J.inf U) := (kap f (J.inf U)).toAlgebra
  letI : Algebra R Γ(X, J.inf U) :=
    ((rho U hne f hS κ hAlg J hJ).comp (algebraMap R (chart (R := R) S J))).toAlgebra
  haveI : IsScalarTower R (chart (R := R) S J) Γ(X, J.inf U) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R K Γ(X, J.inf U) :=
    IsScalarTower.of_algebraMap_eq' (rho_alg U hne f hS κ hAlg J hJ)
  haveI := isLocalization_K κ hκ hfrac
  haveI := isLocalization_sections U hne f hS κ hAlg hκ hfrac J hJ hgenJ
  haveI : Algebra.IsPushout R (chart (R := R) S J) K Γ(X, J.inf U) :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors R) K (chart (R := R) S J) Γ(X, J.inf U)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R (chart (R := R) S J) K Γ(X, J.inf U))

end PMap3

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite

section PMap4

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → X.Opens)
variable (hne : ∀ i, (U i : Set X).Nonempty) {S : ι → Finset X.functionField}
variable {R : Type} [CommRing R] [Algebra R X.functionField]
variable (f : X ⟶ Spec (.of K))
    (hS : ∀ i, ∀ s ∈ S i, s ∈ (gam U hne {i} (Finset.singleton_nonempty i)).range)
    (κ : R →+* K) (hAlg : algebraMap R X.functionField = (kapF f).comp κ)
variable [IsSeparated f] (hU : ∀ i, IsAffineOpen (U i)) [GlueOK R S]
variable (hκ : Function.Injective κ) (hfrac : ∀ x : K, ∃ r s : R, s ≠ 0 ∧ κ s * x = κ r)
    (hgen : ∀ (J : Finset ι) (hJ : J.Nonempty) (x : Γ(X, J.inf U)), gam U hne J hJ x ∈
        Subring.closure ((⋃ i ∈ J, (S i : Set X.functionField)) ∪ Set.range (kapF f)))

include hU hκ hfrac hgen

theorem isPullback_res {J J' : Finset ι} (hJ : J.Nonempty) (hJ' : J'.Nonempty) (h : J ⊆ J') :
    IsPullback (Spec.map (X.presheaf.map (homOfLE (Finset.inf_mono h)).op))
      (Spec.map (CommRingCat.ofHom (rho U hne f hS κ hAlg J' hJ')))
      (Spec.map (CommRingCat.ofHom (rho U hne f hS κ hAlg J hJ)))
      (Spec.map (CommRingCat.ofHom (incl (R := R) (S := S) h))) := by
  have e1 : Spec.map (X.presheaf.map (homOfLE (Finset.inf_mono h)).op) ≫
      Spec.map (CommRingCat.ofHom (kap f (J.inf U))) =
      Spec.map (CommRingCat.ofHom (kap f (J'.inf U))) := by
    rw [← fromSpec_comp_eq f (affine_finset_inf f U hU J hJ),
      IsAffineOpen.map_fromSpec_assoc (affine_finset_inf f U hU J hJ)
        (affine_finset_inf f U hU J' hJ'), fromSpec_comp_eq]
  have e2 : Spec.map (CommRingCat.ofHom (incl (R := R) (S := S) h)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (chart (R := R) S J))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (chart (R := R) S J'))) := by
    rw [specMap_comp']; rfl
  have s := (isPullback_chart U hne f hS κ hAlg hκ hfrac J' hJ' (hgen J' hJ')).flip
  rw [← e1, ← e2] at s
  refine IsPullback.of_right s ?_ (isPullback_chart U hne f hS κ hAlg hκ hfrac J hJ (hgen J hJ)).flip
  rw [← CommRingCat.ofHom_hom (X.presheaf.map _), specMap_comp', specMap_comp',
    rho_res U hne f hS κ hAlg hJ hJ' h]

theorem preimage_jMap (hcov : ⨆ i, U i = ⊤) (i : ι) :
    jMap U hne f hS κ hAlg hU hcov ⁻¹ᵁ (ιc R S {i} (Finset.singleton_nonempty i)).opensRange =
      ({i} : Finset ι).inf U := by
  apply le_antisymm
  · intro x hx
    change jMap U hne f hS κ hAlg hU hcov x ∈
      Set.range (ιc R S {i} (Finset.singleton_nonempty i)) at hx
    have hxtop : x ∈ ⨆ k, U k := by rw [hcov]; trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hxtop
    have hk1 := Finset.singleton_nonempty k
    have hk' : x ∈ Set.range (affine_finset_inf f U hU {k} hk1).fromSpec := by
      rw [IsAffineOpen.range_fromSpec]; simpa using hk
    obtain ⟨p, rfl⟩ := hk'
    have h2 : jMap U hne f hS κ hAlg hU hcov ((affine_finset_inf f U hU {k} hk1).fromSpec p) ∈
        Set.range (ιc R S {k} hk1) :=
      ⟨Spec.map (CommRingCat.ofHom (rho U hne f hS κ hAlg {k} hk1)) p, by
        rw [← Scheme.Hom.comp_apply, ← fromSpec_jMap U hne f hS κ hAlg hU hcov {k} hk1,
          Scheme.Hom.comp_apply]⟩
    obtain ⟨z, hz⟩ := mem_range_two _ hx h2
    have hJ : ({i} ∪ {k} : Finset ι).Nonempty :=
      (Finset.singleton_nonempty i).mono Finset.subset_union_left
    have hkJ : ({k} : Finset ι) ⊆ {i} ∪ {k} := Finset.subset_union_right
    have h3 : Spec.map (CommRingCat.ofHom (rho U hne f hS κ hAlg {k} hk1)) p =
        Spec.map (CommRingCat.ofHom (incl (R := R) (S := S) hkJ)) z := by
      apply (ιc R S {k} hk1).isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← ι_eq_map_ι hk1 hJ hkJ, hz,
        ← fromSpec_jMap U hne f hS κ hAlg hU hcov {k} hk1, Scheme.Hom.comp_apply]
    have h4 : p ∈ Set.range (Spec.map (X.presheaf.map (homOfLE (Finset.inf_mono hkJ)).op)) := by
      rw [range_fst_of_isPullback (isPullback_res U hne f hS κ hAlg hU hκ hfrac hgen hk1 hJ hkJ)]
      exact ⟨z, h3.symm⟩
    obtain ⟨q, rfl⟩ := h4
    rw [← Scheme.Hom.comp_apply, IsAffineOpen.map_fromSpec (affine_finset_inf f U hU {k} hk1)
      (affine_finset_inf f U hU _ hJ)]
    have h5 : (affine_finset_inf f U hU _ hJ).fromSpec q ∈ ({i} ∪ {k} : Finset ι).inf U := by
      rw [← SetLike.mem_coe, ← IsAffineOpen.range_fromSpec (affine_finset_inf f U hU _ hJ)]
      exact ⟨q, rfl⟩
    have hiJ : ({i} : Finset ι) ⊆ {i} ∪ {k} := Finset.subset_union_left
    exact SetLike.le_def.mp (Finset.inf_mono hiJ) h5
  · intro x hx
    have hi1 := Finset.singleton_nonempty i
    have hx' : x ∈ Set.range (affine_finset_inf f U hU {i} hi1).fromSpec := by
      rw [IsAffineOpen.range_fromSpec]; exact hx
    obtain ⟨p, rfl⟩ := hx'
    change jMap U hne f hS κ hAlg hU hcov ((affine_finset_inf f U hU {i} hi1).fromSpec p) ∈
      Set.range (ιc R S {i} hi1)
    exact ⟨Spec.map (CommRingCat.ofHom (rho U hne f hS κ hAlg {i} hi1)) p, by
      rw [← Scheme.Hom.comp_apply, ← fromSpec_jMap U hne f hS κ hAlg hU hcov {i} hi1,
        Scheme.Hom.comp_apply]⟩

theorem isPullback_jMap (hcov : ⨆ i, U i = ⊤) :
    IsPullback (jMap U hne f hS κ hAlg hU hcov) f (toBase R S)
      (Spec.map (CommRingCat.ofHom κ)) := by
  refine isPullback_of_cover _ _ _ _ (jMap_toBase U hne f hS κ hAlg hU hcov)
    (fun i => (ιc R S {i} (Finset.singleton_nonempty i)).opensRange) ?_ fun i => ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := exists_singleton_mem (S := S) x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · have hi1 := Finset.singleton_nonempty i
    have hA := affine_finset_inf f U hU {i} hi1
    have hpre := preimage_jMap U hne f hS κ hAlg hU hκ hfrac hgen hcov i
    refine (isPullback_chart U hne f hS κ hAlg hκ hfrac {i} hi1 (hgen {i} hi1)).of_iso
      ((affine_finset_inf f U hU {i} hi1).isoSpec.symm ≪≫ X.isoOfEq hpre.symm)
      (ιc R S {i} hi1).isoOpensRange (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [← cancel_mono (ιc R S {i} hi1).opensRange.ι]
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Scheme.Hom.isoOpensRange_hom_ι,
        morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc, IsAffineOpen.isoSpec_inv_ι_assoc]
      rw [fromSpec_jMap U hne f hS κ hAlg hU hcov {i} hi1]
    · simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.comp_id, Category.assoc,
        Scheme.isoOfEq_hom_ι_assoc, IsAffineOpen.isoSpec_inv_ι_assoc]
      rw [fromSpec_comp_eq]
    · simp only [Iso.refl_hom, Category.comp_id, Scheme.Hom.isoOpensRange_hom_ι_assoc]
      rw [ιc_toBase]
    · simp

end PMap4

theorem exists_model_map {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [IsSeparated f]
    {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hne : ∀ i, (U i : Set X).Nonempty) (hcov : ⨆ i, U i = ⊤)
    (S : ι → Finset X.functionField)
    (hS : ∀ i, ∀ s ∈ S i, s ∈ (gam U hne {i} (Finset.singleton_nonempty i)).range)
    (hgen : ∀ (J : Finset ι) (hJ : J.Nonempty) (x : Γ(X, J.inf U)), gam U hne J hJ x ∈
        Subring.closure ((⋃ i ∈ J, (S i : Set X.functionField)) ∪ Set.range (kapF f)))
    (R : Type) [CommRing R] [IsNoetherianRing R] (κ : R →+* K) (hκ : Function.Injective κ)
    (hfrac : ∀ x : K, ∃ r s : R, s ≠ 0 ∧ κ s * x = κ r)
    [Algebra R X.functionField] (hAlg : algebraMap R X.functionField = (kapF f).comp κ)
    [GlueOK R S] :
    ∃ j : X ⟶ glued R S,
      IsPullback j f (toBase R S) (Spec.map (CommRingCat.ofHom κ)) ∧
      ∀ (J : Finset ι) (hJ : J.Nonempty), ∃ ρ : chart (R := R) S J →+* Γ(X, J.inf U),
        (∀ c, gam U hne J hJ (ρ c) = c) ∧
        (affine_finset_inf f U hU J hJ).fromSpec ≫ j =
          Spec.map (CommRingCat.ofHom ρ) ≫ ιc R S J hJ :=
  ⟨jMap U hne f hS κ hAlg hU hcov,
    isPullback_jMap U hne f hS κ hAlg hU hκ hfrac hgen hcov,
    fun J hJ => ⟨rho U hne f hS κ hAlg J hJ, gam_rho U hne f hS κ hAlg J hJ,
      fromSpec_jMap U hne f hS κ hAlg hU hcov J hJ⟩⟩

end AbelianBadPlaces

namespace AbelianBadPlaces

open CategoryTheory Limits Opposite

theorem model_object (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (A : Grp (Over (Spec (.of K)))) [IsProper A.X.hom] [GeometricallyIntegral A.X.hom] :
    ∃ (a : NumberField.RingOfIntegers K) (_ : a ≠ 0) (κ : Localization.Away a →+* K)
      (_ : ∀ z, κ (algebraMap (NumberField.RingOfIntegers K) (Localization.Away a) z) = (z : K))
      (G0 : Scheme.{0}) (gh : G0 ⟶ Spec (.of (Localization.Away a)))
      (_ : LocallyOfFiniteType gh) (_ : QuasiCompact gh) (_ : IsSeparated gh)
      (j : A.X.left ⟶ G0),
      IsPullback j A.X.hom gh (Spec.map (CommRingCat.ofHom κ)) ∧
      (∀ {L : Type} [Field L] (O : ValuationSubring L) (κL : K →+* L)
        (x : Spec (.of L) ⟶ A.X.left) (_ : x ≫ A.X.hom = Spec.map (CommRingCat.ofHom κL))
        (φ : Localization.Away a →+* O) (_ : (algebraMap O L).comp φ = κL.comp κ),
        ∃ l : Spec (.of O) ⟶ G0, Spec.map (CommRingCat.ofHom (algebraMap O L)) ≫ l = x ≫ j ∧
          l ≫ gh = Spec.map (CommRingCat.ofHom φ)) := by
  classical
  set X := A.X.left
  set f := A.X.hom
  haveI : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨ι, _, _, U, hU, hne, hcov⟩ := exists_affine_cover X
  obtain ⟨S, Tg, hS, hgen, hglue⟩ := exists_glueOK f U hU hne
  let U' : ι → X.Opens := fun i => ({i} : Finset ι).inf U
  have hU' : ∀ i, IsAffineOpen (U' i) := fun i => affine_finset_inf f U hU {i}
    (Finset.singleton_nonempty i)
  have hcov' : ∀ p : X, ∃ i, p ∈ U' i := fun p => by
    obtain ⟨i, hi⟩ := hcov p
    exact ⟨i, by simpa [U'] using hi⟩
  have hpre : ∀ i (k : Fin (S i).card), ∃ y : Γ(X, U' i),
      gam U hne {i} (Finset.singleton_nonempty i) y = ((S i).equivFin.symm k).1 := fun i k =>
    hS i _ ((S i).equivFin.symm k).2
  choose g hg using hpre
  obtain ⟨Ti, hTi⟩ := integral_chart f U' g hU' hcov'
  obtain ⟨a, ha, κ, hι, hκ, hfrac, hT⟩ := exists_away_model (Tg ∪ Ti)
  letI : Algebra (Localization.Away a) X.functionField := ((kapF f).comp κ).toAlgebra
  haveI : GlueOK (Localization.Away a) S := by
    obtain ⟨H⟩ := hglue (Localization.Away a) κ (fun t ht => hT t (Finset.mem_union_left _ ht))
    exact ⟨⟨⟨H.fs, H.mem, H.ne, H.span, H.loc⟩⟩⟩
  have hcovU : ⨆ i, U i = ⊤ := by
    rw [eq_top_iff]; intro p _
    obtain ⟨i, hi⟩ := hcov p
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  obtain ⟨j, hpb, hρ⟩ := exists_model_map f U hU hne hcovU S hS hgen (Localization.Away a) κ hκ
    hfrac rfl
  refine ⟨a, ha, κ, hι, glued (Localization.Away a) S, toBase (Localization.Away a) S,
    inferInstance, inferInstance, inferInstance, j, hpb, ?_⟩
  choose ρ hρ1 hρ2 using fun i => hρ {i} (Finset.singleton_nonempty i)
  intro L _ O κL x hx φ hφ
  refine hext_of_model f U hU hne S (Localization.Away a) κ rfl j ρ hρ1 hρ2 ?_ O κL x hx φ hφ
  intro L' _ _ O' hO' x' hx'
  obtain ⟨i, h, hk⟩ := hTi L' O' (fun t ht => by
    obtain ⟨r, rfl⟩ := hT t (Finset.mem_union_right _ ht)
    exact hO' r) x' hx'
  refine ⟨i, h, fun s hs => ?_⟩
  have e : ρ i ⟨s, subset_chart S (Finset.mem_singleton_self i) hs⟩ =
      g i ((S i).equivFin ⟨s, hs⟩) := by
    apply gam_injective U hne {i} (Finset.singleton_nonempty i)
    rw [hρ1, hg, Equiv.symm_apply_apply]
  rw [e]
  exact hk _

end AbelianBadPlaces
