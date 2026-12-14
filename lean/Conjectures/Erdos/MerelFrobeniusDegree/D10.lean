import Conjectures.Erdos.MerelFrobeniusDegree.D09
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

-- Intersection.TopDimension
section

/-!
# Dimension at a closed point of an algebraic group

Translation identifies the coheights of closed points. Krull's height theorem
then bounds the dimension of the group by the number of equations cutting
out any nonempty discrete subscheme.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry TopologicalSpace Order

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Over (Spec (.of K))}

/-- Every closed point of the group has full local dimension. -/
theorem dim_eq_stalk_of_closed [LocallyOfFiniteType A.hom] (G : PointLaw A)
    (x : A.left) (hx : IsClosed {x}) :
    topologicalKrullDim A.left = ringKrullDim (A.left.presheaf.stalk x) := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  rw [ringKrullDim_stalk_eq_coheight, topologicalKrullDim,
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := A.left))]
  refine le_antisymm ?_ (coheight_le_krullDim x)
  rw [krullDim_eq_iSup_coheight]
  refine iSup_le fun y => WithBot.coe_le_coe.mpr ?_
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty y).closure isClosed_closure.isLocallyClosed
  have hzy : z ≤ y := specializes_iff_mem_closure.mpr hz
  obtain ⟨a, rfl⟩ := translation_transitive G x z hx hzc
  exact (coheight_anti hzy).trans_eq (coheight_eq_of_isOpenImmersion (translation G a).hom)

private theorem dim_le_stalk_quotient_add {X : Scheme.{u}} [IsLocallyNoetherian X]
    {n : ℕ} (I : Fin n → X.IdealSheafData) (hp : ∀ i, PrincipalStalks (I i))
    (z : (iSup I).subscheme) :
    ringKrullDim (X.presheaf.stalk ((iSup I).subschemeι z)) ≤
      ringKrullDim ((iSup I).subscheme.presheaf.stalk z) + n := by
  classical
  let x := (iSup I).subschemeι z
  let f := ((iSup I).subschemeι.stalkMap z).hom
  choose a ha using fun i => hp i x
  let s := Finset.univ.image a
  have hs : Ideal.span (s : Set (X.presheaf.stalk x)) = RingHom.ker f := by
    rw [← stalkIdeal_eq_ker, stalkIdeal_intersection x a ha]
    change Ideal.span _ = Ideal.span {r | r ∈ List.ofFn a}
    simp [s, List.mem_ofFn, Set.range]
  have hj := ringKrullDim_le_ringKrullDim_quotient_add_card s
    (Ideal.span_le.mp (hs.le.trans f.ker_le_jacobson_of_isLocalHom))
  have hc : s.card ≤ n := Finset.card_image_le.trans (by simp)
  rw [hs, ringKrullDim_eq_of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective (f := f) ((iSup I).subschemeι.stalkMap_surjective z))] at hj
  exact hj.trans (add_le_add_right (Nat.cast_le.mpr hc) _)

/-- A nonempty discrete intersection of locally principal ideals has at
least as many equations as the dimension of the group. -/
theorem dim_le_of_discrete_cut [LocallyOfFiniteType A.hom] (G : PointLaw A)
    {n : ℕ} (I : Fin n → A.left.IdealSheafData) (hp : ∀ i, PrincipalStalks (I i))
    [DiscreteTopology (iSup I).subscheme] (z : (iSup I).subscheme) :
    topologicalKrullDim A.left ≤ n := by
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have hx := (iSup I).subschemeι.isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := z))
  rw [Set.image_singleton] at hx
  rw [dim_eq_stalk_of_closed G _ hx]
  refine (dim_le_stalk_quotient_add I hp z).trans ?_
  have hd := topologicalKrullDim_zero_of_discreteTopology (iSup I).subscheme
  rw [topologicalKrullDim,
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := (iSup I).subscheme))] at hd
  rw [ringKrullDim_stalk_eq_coheight]
  simpa using add_le_add_left ((coheight_le_krullDim z).trans hd) (n : WithBot ℕ∞)

end MerelFD.Intersection

end

-- Intersection.TopPositive
section

/-!
# Positivity from affine complements

If a cut misses the next support it lies inside an affine open. Being proper,
the cut is then finite over the field. The height bound rules this out while
the number of equations is smaller than the dimension.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- A proper closed subscheme contained in an affine open is discrete. -/
theorem discrete_of_support_subset_affine (p : X ⟶ Spec (.of K)) [IsProper p]
    (J : X.IdealSheafData) (U : X.Opens) (hu : IsAffineOpen U)
    (h : (J.support : Set X) ⊆ U) : DiscreteTopology J.subscheme := by
  have he : J.subschemeι ⁻¹ᵁ U = ⊤ := top_unique fun z _ => h z.property
  have hu' := hu.preimage J.subschemeι
  rw [he] at hu'
  have : IsAffine (⊤ : J.subscheme.Opens).toScheme := hu'
  have : IsAffine J.subscheme := .of_isIso J.subscheme.topIso.inv
  have : IsFinite (J.subschemeι ≫ p) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have : IsLocallyArtinian (Spec (.of K)) :=
    Scheme.isLocallyArtinianScheme_Spec.mpr (inferInstanceAs (IsArtinianRing K))
  have : IsLocallyArtinian J.subscheme := .of_locallyQuasiFinite (J.subschemeι ≫ p)
  infer_instance

/-- Affine complements persist under affine pullback, in particular under translation. -/
theorem affine_compl_comap {Y : Scheme.{u}} {I : X.IdealSheafData}
    (ha : IsAffineOpen I.support.compl) (f : Y ⟶ X) [IsAffineHom f] :
    IsAffineOpen (I.comap f).support.compl := by
  rw [Scheme.IdealSheafData.support_comap]
  exact ha.preimage f

variable [IsAlgClosed K] {A : Over (Spec (.of K))} [IsProper A.hom] {g : ℕ}

/-- Up to the dimension of a proper group, locally principal cuts with
affine complements have nonempty common support. -/
theorem cut_nonempty (G : PointLaw A) (hdim : (g : WithBot ℕ∞) ≤ topologicalKrullDim A.left)
    (I : Fin g → A.left.IdealSheafData) (hp : ∀ i, PrincipalStalks (I i))
    (ha : ∀ i, IsAffineOpen (I i).support.compl) :
    (⋂ i, ((I i).support : Set A.left)).Nonempty := by
  induction g with
  | zero =>
    let _ := G.group (Over.mk (𝟙 _))
    exact ⟨(0 : SectionPoint A).left (IsLocalRing.closedPoint K),
      Set.mem_iInter.mpr fun i => Fin.elim0 i⟩
  | succ n ih =>
    let J (i : Fin n) := I i.castSucc
    have hlt : (n : WithBot ℕ∞) < topologicalKrullDim A.left :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hdim
    have hp' : ∀ i, PrincipalStalks (J i) := fun i => hp i.castSucc
    obtain ⟨x, hx⟩ := ih hlt.le J hp' (fun i => ha i.castSucc)
    rw [← cut_support] at hx
    let z : (iSup J).subscheme := ⟨x, hx⟩
    by_contra h
    have hs : ((iSup J).support : Set A.left) ⊆ (I (Fin.last n)).support.compl := by
      intro y hy
      rw [cut_support] at hy
      intro hy'
      refine h ⟨y, Set.mem_iInter.mpr ?_⟩
      exact Fin.lastCases hy' (fun i => Set.mem_iInter.mp hy i)
    have := discrete_of_support_subset_affine A.hom _ _ (ha _) hs
    exact hlt.not_ge (dim_le_of_discrete_cut G J hp' z)

/-- Positivity of the scheme-theoretic degree of any valid tuple of translates. -/
theorem IsMovedDegree.pos {G : PointLaw A} {D : Fin g → A.left.IdealSheafData} {d : ℕ∞}
    (h : IsMovedDegree G D d) (hdim : (g : WithBot ℕ∞) ≤ topologicalKrullDim A.left)
    (hp : ∀ i, PrincipalStalks (D i)) (ha : ∀ i, IsAffineOpen (D i).support.compl) :
    0 < d := by
  obtain ⟨a, _, hf, rfl⟩ := h
  exact (intersectionDegree_pos_iff A.hom _ hf).mpr
    (cut_nonempty G hdim _ (fun i => (hp i).comap _)
      (fun i => affine_compl_comap (ha i) (translation G (a i)).hom))

end MerelFD.Intersection

end

-- Intersection.TopLastFactor
section

/-!
# Splitting the last Cartier equation

Move the product once. Each factor then contains the same regular element
on the preceding cut, and its new support is contained in that of the
product. This works even for coincident factors.
-/

namespace MerelFD.Intersection

open AlgebraicGeometry CategoryTheory

universe u

variable {X Y : Scheme.{u}} {g : ℕ}

theorem stalkIdeal_mul (D E : X.IdealSheafData) (x : X) :
    stalkIdeal (D * E) x = stalkIdeal D x * stalkIdeal E x := by
  simp only [stalkIdeal, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

theorem stalkIdeal_comap_mul (D E : X.IdealSheafData) (f : Y ⟶ X) (x : Y) :
    stalkIdeal ((D * E).comap f) x =
      stalkIdeal (D.comap f) x * stalkIdeal (E.comap f) x := by
  rw [stalkIdeal_comap, stalkIdeal_mul, Ideal.map_mul, stalkIdeal_comap, stalkIdeal_comap]

theorem PrincipalStalks.mul {D E : X.IdealSheafData}
    (h : PrincipalStalks D) (k : PrincipalStalks E) : PrincipalStalks (D * E) := by
  intro x
  obtain ⟨a, ha⟩ := h x
  obtain ⟨b, hb⟩ := k x
  exact ⟨a * b, by rw [stalkIdeal_mul, ha, hb, Ideal.span_singleton_mul_span_singleton]⟩

theorem StalkRegularElement.mono_stalk {J D E : X.IdealSheafData}
    (h : StalkRegularElement J D) (hle : ∀ x : X, stalkIdeal D x ≤ stalkIdeal E x) :
    StalkRegularElement J E := by
  intro U x hx
  obtain ⟨a, ha, hr⟩ := h U x hx
  have hi := hle x
  rw [stalkIdeal_eq_map D U x hx, stalkIdeal_eq_map E U x hx] at hi
  exact ⟨a, hi ha, hr⟩

variable {P I J : Fin (g + 1) → X.IdealSheafData}

/-- The initial segment is unchanged and the last ideal is enlarged stalkwise. -/
structure LastFactor (P I : Fin (g + 1) → X.IdealSheafData) : Prop where
  same : ∀ j, j < Fin.last g → P j = I j
  le : ∀ x : X, stalkIdeal (P (Fin.last g)) x ≤ stalkIdeal (I (Fin.last g)) x

theorem LastFactor.preceding_eq (h : LastFactor P I) (i : Fin (g + 1)) :
    preceding P i = preceding I i :=
  preceding_congr fun j hj => h.same j (hj.trans_le (Fin.le_last _))

theorem LastFactor.regular (h : LastFactor P I) (hp : RegularCuts P) : RegularCuts I := by
  intro i
  rw [← h.preceding_eq]
  rcases (Fin.le_last i).eq_or_lt with rfl | hi
  · exact (hp _).mono_stalk h.le
  · rw [← h.same i hi]
    exact hp i

theorem LastFactor.support (h : LastFactor P I) :
    ((iSup I).support : Set X) ⊆ (iSup P).support := by
  rw [cut_support, cut_support]
  intro x hx
  refine Set.mem_iInter.mpr fun i => ?_
  have hi := Set.mem_iInter.mp hx i
  rcases (Fin.le_last i).eq_or_lt with rfl | hj
  · by_contra hn
    have ht := h.le x
    rw [stalkIdeal_eq_top_of_notMem_support _ x hn, top_le_iff] at ht
    exact (stalkIdeal_eq_top_iff_notMem_support _ x).mp ht hi
  · rwa [h.same i hj]

theorem LastFactor.finite (h : LastFactor P I) (hf : FiniteCuts P) : FiniteCuts I := by
  unfold FiniteCuts at hf ⊢
  rw [← cut_support] at hf ⊢
  exact hf.subset h.support

theorem iSup_eq_preceding_last (P : Fin (g + 1) → X.IdealSheafData) :
    iSup P = preceding P (Fin.last g) ⊔ P (Fin.last g) := by
  refine le_antisymm (iSup_le fun i => ?_) (sup_le ?_ (le_iSup P _))
  · rcases (Fin.le_last i).eq_or_lt with rfl | hi
    · exact le_sup_right
    · exact le_sup_of_le_left (le_iSup₂ (f := fun j (_ : j < Fin.last g) => P j) i hi)
  · exact iSup_le fun j => iSup_le fun _ => le_iSup P j

theorem length_sup_product {R : Type*} [CommRing R] (L : Ideal R) (a b : R)
    (hb : IsSMulRegular (R ⧸ L) b) :
    Module.length R (R ⧸ L ⊔ Ideal.span {a * b}) =
      Module.length R (R ⧸ L ⊔ Ideal.span {a}) +
      Module.length R (R ⧸ L ⊔ Ideal.span {b}) := by
  rw [length_quot_sup_span, length_quot_sup_span, length_quot_sup_span, map_mul]
  have hr : ∀ z : R ⧸ L, Ideal.Quotient.mk L b * z = 0 → z = 0 := by
    intro z hz
    apply hb
    change Ideal.Quotient.mk L b * z = Ideal.Quotient.mk L b * 0
    rw [hz, mul_zero]
  exact Ring.ord_mul _ (mem_nonZeroDivisors_iff.mpr ⟨hr, fun z hz => hr z ((mul_comm _ _).trans hz)⟩)

theorem length_last_product (hi : LastFactor P I) (hj : LastFactor P J)
    (hp : RegularCuts P) (ha : PrincipalStalks (I (Fin.last g)))
    (hb : PrincipalStalks (J (Fin.last g))) (x : X)
    (hm : stalkIdeal (P (Fin.last g)) x =
      stalkIdeal (I (Fin.last g)) x * stalkIdeal (J (Fin.last g)) x) :
    Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ stalkIdeal (iSup P) x) =
      Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ stalkIdeal (iSup I) x) +
      Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ stalkIdeal (iSup J) x) := by
  obtain ⟨a, hxa⟩ := ha x
  obtain ⟨b, hxb⟩ := hb x
  have hr := ((hp _).mono_stalk hj.le).stalkIdeal_generator x b hxb
  rw [iSup_eq_preceding_last P, iSup_eq_preceding_last I, iSup_eq_preceding_last J,
    stalkIdeal_sup, stalkIdeal_sup, stalkIdeal_sup, ← hi.preceding_eq, ← hj.preceding_eq,
    hm, hxa, hxb, Ideal.span_singleton_mul_span_singleton]
  exact length_sup_product _ a b hr

end MerelFD.Intersection

end

-- Intersection.TopSymmetry
section

/-!
# Symmetry of the moved intersection degree

At each point of the common support all the local equations lie in the
maximal ideal. This allows permutation of the weakly regular sequence.
The scheme cut out by the equations is unchanged, including multiplicities.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry RingTheory.Sequence

universe u

variable {X : Scheme.{u}} {g : ℕ} {I : Fin g → X.IdealSheafData}

/-- Regularity along the common vanishing locus is invariant under reordering. -/
theorem RegularOnCut.perm [IsLocallyNoetherian X] (h : RegularOnCut I)
    (e : Equiv.Perm (Fin g)) : RegularOnCut (I ∘ e) := by
  intro x hx a ha
  have he : iSup (I ∘ e) = iSup I := e.surjective.iSup_comp I
  rw [he] at hx
  have ha' (j : Fin g) : stalkIdeal (I j) x = Ideal.span {(a ∘ e.symm) j} := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ha (e.symm j)
  refine IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal
    (h x hx (a ∘ e.symm) ha') (Equiv.Perm.ofFn_comp_perm e.symm a) ?_
  intro r hr
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hr
  have hne : stalkIdeal (iSup I) x ≠ ⊤ :=
    fun htop => (stalkIdeal_eq_top_iff_notMem_support _ _).mp htop hx
  apply IsLocalRing.le_maximalIdeal hne
  rw [stalkIdeal_iSup]
  apply (le_iSup (fun i => stalkIdeal (I i) x) j)
  rw [ha']
  exact Ideal.subset_span (Set.mem_singleton _)

theorem FiniteCuts.perm (h : FiniteCuts I) (e : Equiv.Perm (Fin g)) :
    FiniteCuts (I ∘ e) := by
  unfold FiniteCuts at h ⊢
  rw [← cut_support, show iSup (I ∘ e) = iSup I from e.surjective.iSup_comp I, cut_support]
  exact h

variable {K : Type u} [Field K]

private theorem finiteDegree_subscheme_congr (p : X ⟶ Spec (.of K))
    {J L : X.IdealSheafData} [IsFinite (J.subschemeι ≫ p)] [IsFinite (L.subschemeι ≫ p)]
    (he : J = L) : finiteDegree (J.subschemeι ≫ p) = finiteDegree (L.subschemeι ≫ p) := by
  subst L
  rfl

/-- Reordering preserves the full scheme-theoretic intersection degree. -/
theorem intersectionDegree_perm (p : X ⟶ Spec (.of K)) [IsProper p]
    (h : FiniteCuts I) (e : Equiv.Perm (Fin g)) :
    intersectionDegree p (I ∘ e) (h.perm e) = intersectionDegree p I h := by
  have := (h.perm e).isFinite p
  have := h.isFinite p
  exact finiteDegree_subscheme_congr p (show iSup (I ∘ e) = iSup I from e.surjective.iSup_comp I)

variable {A : Over (Spec (.of K))} [IsProper A.hom]
    {G : PointLaw A} {D : Fin g → A.left.IdealSheafData} {d : ℕ∞}

/-- Permute the translating points together with their corresponding ideals. -/
theorem IsMovedDegree.perm (h : IsMovedDegree G D d) (e : Equiv.Perm (Fin g)) :
    IsMovedDegree G (D ∘ e) d := by
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨a, hr, hf, hd⟩ := h
  exact ⟨a ∘ e, hr.perm e, hf.perm e, (intersectionDegree_perm A.hom hf e).trans hd⟩

end MerelFD.Intersection

end

-- Intersection.TopMovable
section

/-!
# The monoid of movable equations and the numerical top product

On an integral scheme these are locally principal ideals with proper
support. Multiplication represents addition of effective divisors.
The unit cuts out the empty subscheme. Degrees use natural numbers since
a moved intersection is finite.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

theorem proper_support_mul {X : Scheme.{u}} [PreirreducibleSpace X]
    {D E : X.IdealSheafData} (hd : (D.support : Set X) ≠ Set.univ)
    (he : (E.support : Set X) ≠ Set.univ) : ((D * E).support : Set X) ≠ Set.univ := by
  obtain ⟨x, hx, hy⟩ := nonempty_preirreducible_inter D.support.isClosed.isOpen_compl
    E.support.isClosed.isOpen_compl (Set.nonempty_compl.mpr hd) (Set.nonempty_compl.mpr he)
  exact Set.nonempty_compl.mp ⟨x, fun h => Or.elim h hx hy⟩

/-- The support condition is stable under products by irreducibility. -/
noncomputable def movableIdeals (X : Scheme.{u}) [IrreducibleSpace X] :
    Submonoid X.IdealSheafData where
  carrier := {D | PrincipalStalks D ∧ (D.support : Set X) ≠ Set.univ}
  one_mem' := by
    change PrincipalStalks (⊤ : X.IdealSheafData) ∧ _
    constructor
    · intro x
      exact ⟨1, by rw [stalkIdeal_eq_top_of_notMem_support _ x (by simp; exact fun h => h),
        Ideal.span_singleton_one]⟩
    · change (((⊤ : X.IdealSheafData).support) : Set X) ≠ Set.univ
      simpa using (Set.empty_ne_univ : (∅ : Set X) ≠ Set.univ)
  mul_mem' h k := ⟨h.1.mul k.1, proper_support_mul h.2 k.2⟩

abbrev Movable (X : Scheme.{u}) [IrreducibleSpace X] := ↥(movableIdeals X)

variable {X : Scheme.{u}} [IrreducibleSpace X]

theorem movable_principal (D : Movable X) : PrincipalStalks D.val := D.property.1

theorem movable_support (D : Movable X) : (D.val.support : Set X) ≠ Set.univ :=
  D.property.2

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Over (Spec (.of K))}
    [IsProper A.hom] [IrreducibleSpace A.left] {g : ℕ}
    (G : PointLaw A) (hdim : topologicalKrullDim A.left ≤ g)

theorem existsUnique_topProduct (D : Fin g → Movable A.left) (h : topologicalKrullDim A.left ≤ g) :
    ∃! d : ℕ, IsMovedDegree G (fun i => (D i).val) d := by
  obtain ⟨d, hd, hu⟩ := existsUnique_movedDegree G h (fun i => movable_principal (D i))
    (fun i => movable_support (D i))
  have he := ENat.natCast_toNat (ne_of_lt hd.lt_top)
  refine ⟨d.toNat, he.symm ▸ hd, ?_⟩
  intro n hn
  exact Nat.cast_injective (R := ℕ∞) ((hu _ hn).trans he.symm)

noncomputable def topProduct (D : Fin g → Movable A.left) : ℕ :=
  (existsUnique_topProduct G D hdim).exists.choose

theorem topProduct_spec (D : Fin g → Movable A.left) :
    IsMovedDegree G (fun i => (D i).val) (topProduct G hdim D) :=
  (existsUnique_topProduct G D hdim).exists.choose_spec

theorem topProduct_eq (D : Fin g → Movable A.left) {d : ℕ∞}
    (h : IsMovedDegree G (fun i => (D i).val) d) :
    (topProduct G hdim D : ℕ∞) = d :=
  (topProduct_spec G hdim D).unique (fun i => movable_principal (D i)) h

theorem topProduct_perm (D : Fin g → Movable A.left) (e : Equiv.Perm (Fin g)) :
    topProduct G hdim (D ∘ e) = topProduct G hdim D :=
  Nat.cast_injective (R := ℕ∞) (topProduct_eq G hdim _ ((topProduct_spec G hdim D).perm e))

theorem topProduct_pos (D : Fin g → Movable A.left)
    (h : (g : WithBot ℕ∞) ≤ topologicalKrullDim A.left)
    (ha : ∀ i, IsAffineOpen (D i).val.support.compl) : 0 < topProduct G hdim D :=
  Nat.cast_pos (α := ℕ∞) |>.mp
    ((topProduct_spec G hdim D).pos h (fun i => movable_principal (D i)) ha)

end MerelFD.Intersection

end
