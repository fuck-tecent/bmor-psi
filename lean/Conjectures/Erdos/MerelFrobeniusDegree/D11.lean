import Conjectures.Erdos.MerelFrobeniusDegree.D09
import Conjectures.Erdos.MerelFrobeniusDegree.D10
import Mathlib.Algebra.Module.Submodule.Union

-- Intersection.TopLength
section

/-!
# Finite intersection degree as a sum of stalk lengths

A closed affine presentation realizes each local ring of the intersection
as a quotient of the ambient stalk. Over an algebraically closed field the
residue degrees are all one, including for a nonreduced finite intersection.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry

universe u

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem length_self_equiv (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  let _ := e.toRingHom.toAlgebra
  let a := AlgEquiv.ofBijective (Algebra.ofId R S) e.bijective
  exact a.toLinearEquiv.length_eq.trans (Module.length_eq_of_surjective e.surjective)

private theorem length_ker (f : R →+* S) (hf : Function.Surjective f) :
    Module.length R (R ⧸ RingHom.ker f) = Module.length S S := by
  let _ := f.toAlgebra
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hf
  exact e.toLinearEquiv.length_eq.trans (Module.length_eq_of_surjective hf)

end Algebra

variable {X : Scheme.{u}}

/-- Adding extra points outside the closed subscheme contributes zero. -/
theorem stalkLength_eq_zero_of_notMem_support (J : X.IdealSheafData) (x : X)
    (hx : x ∉ J.support) :
    Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ stalkIdeal J x) = 0 := by
  rw [stalkIdeal_eq_top_of_notMem_support _ _ hx, Module.length_quotient, Order.coheight_top]

/-- The length of the ambient stalk quotient equals the length at the
corresponding prime of any affine closed presentation. -/
theorem stalkLength_eq_localLength (A : Type u) [CommRing A] (i : Spec (.of A) ⟶ X)
    [IsClosedImmersion i] (z : PrimeSpectrum A) :
    Module.length (X.presheaf.stalk (i z))
      (X.presheaf.stalk (i z) ⧸ stalkIdeal i.ker (i z)) =
      localLength (⊥ : Ideal A) z.asIdeal := by
  rw [stalkIdeal_ker i z, length_ker (i.stalkMap z).hom (i.stalkMap_surjective z)]
  refine (length_self_equiv (StructureSheaf.stalkIso A z).symm.toRingEquiv).trans ?_
  unfold localLength
  rw [Ideal.map_bot, Module.length_quotient, Module.length_eq_coheight]

variable {K : Type u} [Field K] [IsAlgClosed K]

private theorem residue_degree_one (A : Type u) [CommRing A] [Algebra K A]
    [Module.Finite K A] (q : (⊥ : Ideal K).primesOver A) :
    Module.finrank K q.1.ResidueField = 1 := by
  have : q.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ (⊥ : Ideal K)
  have : Module.Finite K q.1.ResidueField := Module.Finite.trans A _
  let e := AlgEquiv.ofBijective (Algebra.ofId K q.1.ResidueField)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := q.1.ResidueField))
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]

/-- Index the weighted cycle by the points of the ambient scheme. -/
theorem cycleDegree_eq_sum_stalkLength (A : Type u) [CommRing A] [Algebra K A]
    [Module.Finite K A] (i : Spec (.of A) ⟶ X) [IsClosedImmersion i]
    {J : X.IdealSheafData} (hiJ : i.ker = J)
    (T : Finset X) (ht : (J.support : Set X) ⊆ T) :
    cycleDegree K A = ∑ x ∈ T, Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ stalkIdeal J x) := by
  subst J
  let _ := (Algebra.QuasiFinite.finite_primesOver (S := A) (⊥ : Ideal K)).fintype
  let j : (⊥ : Ideal K).primesOver A → PrimeSpectrum A := fun q => ⟨q.1, q.2.1⟩
  have hj : Function.Injective j :=
    fun _ _ h => Subtype.ext (congrArg PrimeSpectrum.asIdeal h)
  have hi : (i.ker.support : Set X) = Set.range i := by
    rw [i.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
  unfold cycleDegree
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_of_injOn (fun q => i (j q))
    (i.isClosedEmbedding.injective.comp hj).injOn ?_ ?_ ?_
  · intro q _
    exact ht (hi.symm ▸ Set.mem_range_self (f := i) (j q))
  · intro x _ hx
    apply stalkLength_eq_zero_of_notMem_support
    change x ∉ (i.ker.support : Set X)
    rw [hi]
    rintro ⟨z, rfl⟩
    change PrimeSpectrum A at z
    let q : (⊥ : Ideal K).primesOver A :=
      ⟨z.asIdeal, z.isPrime, ⟨(Ideal.eq_bot_of_prime (z.asIdeal.under K)).symm⟩⟩
    exact hx ⟨q, Finset.mem_univ _, rfl⟩
  · intro q _
    rw [residue_degree_one A q, Nat.cast_one, mul_one, stalkLength_eq_localLength A i (j q)]

/-- Compute the degree by local lengths over the ambient local rings.
The summation set may be any finite superset of the common support. -/
theorem intersectionDegree_eq_sum_stalkLength {g : ℕ} (p : X ⟶ Spec (.of K))
    [IsProper p] (I : Fin g → X.IdealSheafData) (h : FiniteCuts I)
    (T : Finset X) (ht : ((iSup I).support : Set X) ⊆ T) :
    intersectionDegree p I h = ∑ x ∈ T, Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ stalkIdeal (iSup I) x) := by
  let Z := (iSup I).subscheme
  let j := (iSup I).subschemeι
  have : IsFinite (j ≫ p) := h.isFinite p
  have : IsAffine Z := isAffine_of_isAffineHom (j ≫ p)
  let i := Z.isoSpec.inv ≫ j
  have hi : i.ker = iSup I :=
    (Scheme.Hom.ker_comp_of_isIso Z.isoSpec.inv j).trans (iSup I).ker_subschemeι
  let a := Spec.preimage (i ≫ p)
  have ha : Spec.map a = i ≫ p := Spec.map_preimage _
  let alg : Algebra K Γ(Z, ⊤) := a.hom.toAlgebra
  have hfin : Module.Finite K Γ(Z, ⊤) := (IsFinite.SpecMap_iff a).mp (by
    rw [ha]
    unfold i
    rw [Category.assoc]
    infer_instance)
  have hd : intersectionDegree p I h = cycleDegree K Γ(Z, ⊤) :=
    intersectionDegree_eq_cycleDegree p I h Γ(Z, ⊤) i hi ha.symm
  exact hd.trans (@cycleDegree_eq_sum_stalkLength X K _ _ Γ(Z, ⊤) _ alg hfin i _ _ hi T ht)

end MerelFD.Intersection

end

-- Intersection.TopAdditive
section

/-!
# Additivity in one slot of the top product

A single movement of the product provides compatible intersections for
both factors. Sum their lengths over the *same* finite set, allowing a
zero summand wherever a factor is a unit.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u
variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} {g : ℕ}

theorem intersectionDegree_last_product (p : X ⟶ Spec (.of K)) [IsProper p]
    {P I J : Fin (g + 1) → X.IdealSheafData}
    (hi : LastFactor P I) (hj : LastFactor P J)
    (hp : RegularCuts P) (hf : FiniteCuts P) (ha : PrincipalStalks (I (Fin.last g)))
    (hb : PrincipalStalks (J (Fin.last g)))
    (hm : ∀ x : X, stalkIdeal (P (Fin.last g)) x =
      stalkIdeal (I (Fin.last g)) x * stalkIdeal (J (Fin.last g)) x) :
    intersectionDegree p P hf =
      intersectionDegree p I (hi.finite hf) + intersectionDegree p J (hj.finite hf) := by
  classical
  have hF : ((iSup P).support : Set X).Finite := by rw [cut_support]; exact hf
  let T := hF.toFinset
  have ht : ((iSup P).support : Set X) ⊆ T := fun x hx => hF.mem_toFinset.mpr hx
  rw [intersectionDegree_eq_sum_stalkLength p P hf T ht,
    intersectionDegree_eq_sum_stalkLength p I _ T (hi.support.trans ht),
    intersectionDegree_eq_sum_stalkLength p J _ T (hj.support.trans ht), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => length_last_product hi hj hp ha hb x (hm x)

variable {A : Over (Spec (.of K))} [IsProper A.hom] [IrreducibleSpace A.left]
    (G : PointLaw A)

theorem topProduct_last_mul (hdim : topologicalKrullDim A.left ≤ (↑(g + 1 : ℕ)))
    (P I J : Fin (g + 1) → Movable A.left)
    (hi : ∀ j, j < Fin.last g → P j = I j) (hj : ∀ j, j < Fin.last g → P j = J j)
    (hm : P (Fin.last g) = I (Fin.last g) * J (Fin.last g)) :
    topProduct G hdim P = topProduct G hdim I + topProduct G hdim J := by
  obtain ⟨a, hr, hf⟩ := exists_regular_translates G hdim (fun i => (P i).val)
    (fun i => movable_support (P i))
  let C (L : Fin (g + 1) → Movable A.left) := translateCuts G (fun i => (L i).val) a
  have mul (x : A.left) : stalkIdeal (C P (Fin.last g)) x =
      stalkIdeal (C I (Fin.last g)) x * stalkIdeal (C J (Fin.last g)) x := by
    simp only [C, translateCuts, hm]
    exact stalkIdeal_comap_mul _ _ _ _
  have hl : LastFactor (C P) (C I) := by
    refine ⟨fun j h => ?_, fun x => by rw [mul]; exact Ideal.mul_le_left⟩
    simp only [C, translateCuts, hi j h]
  have hk : LastFactor (C P) (C J) := by
    refine ⟨fun j h => ?_, fun x => by rw [mul]; exact Ideal.mul_le_right⟩
    simp only [C, translateCuts, hj j h]
  have eq (L : Fin (g + 1) → Movable A.left) (h : RegularCuts (C L)) (f : FiniteCuts (C L)) :
      (topProduct G hdim L : ℕ∞) = intersectionDegree A.hom (C L) f :=
    topProduct_eq G hdim L ⟨a, h.onCut, f, rfl⟩
  apply Nat.cast_injective (R := ℕ∞)
  rw [Nat.cast_add, eq P hr hf, eq I (hl.regular hr) (hl.finite hf),
    eq J (hk.regular hr) (hk.finite hf)]
  exact intersectionDegree_last_product A.hom hl hk hr hf
    ((movable_principal (I _)).comap _) ((movable_principal (J _)).comap _) mul

variable (hdim : topologicalKrullDim A.left ≤ g)

/-- Additivity in any chosen slot, including repeated inputs. -/
theorem topProduct_mul (D : Fin g → Movable A.left) (i : Fin g) (a b : Movable A.left) :
    topProduct G hdim (Function.update D i (a * b)) =
      topProduct G hdim (Function.update D i a) + topProduct G hdim (Function.update D i b) := by
  cases g with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := Equiv.swap i (Fin.last n)
    have he : e (Fin.last n) = i := Equiv.swap_apply_right _ _
    have hn (j : Fin (n + 1)) (hj : j < Fin.last n) : e j ≠ i :=
      fun h => hj.ne (e.injective (h.trans he.symm))
    rw [← topProduct_perm G hdim (Function.update D i (a * b)) e,
      ← topProduct_perm G hdim (Function.update D i a) e,
      ← topProduct_perm G hdim (Function.update D i b) e]
    refine topProduct_last_mul G hdim _ _ _ ?_ ?_ ?_
    · intro j hj
      simp only [Function.comp_apply, Function.update_of_ne (hn j hj)]
    · intro j hj
      simp only [Function.comp_apply, Function.update_of_ne (hn j hj)]
    · simp only [Function.comp_apply, he, Function.update_self]

theorem topProduct_one (D : Fin g → Movable A.left) (i : Fin g) :
    topProduct G hdim (Function.update D i 1) = 0 := by
  have h := topProduct_mul G hdim D i 1 1
  rw [one_mul] at h
  omega

end MerelFD.Intersection

end

-- Intersection.TopProjection
section

/-!
# Projection for intersections already in regular position

Flat pullback preserves regularity at each successive cut. In particular the
zero tuple witnesses the moved degree upstairs. This argument does not
require any compatibility of the finite flat morphism with translations.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {g : ℕ} {I : Fin g → X.IdealSheafData}

/-- Pull back the witness of regularity along the flat local ring map. -/
theorem StalkRegularElement.comap {J D : X.IdealSheafData}
    (h : StalkRegularElement J D) (f : Y ⟶ X) [Flat f] :
    StalkRegularElement (J.comap f) (D.comap f) := by
  intro V y hy
  obtain ⟨U, hU, hu, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show f y ∈ (⊤ : X.Opens) from Set.mem_univ _)
  let W : X.affineOpens := ⟨U, hU⟩
  obtain ⟨a, ha, hr⟩ := h W (f y) hu
  dsimp only
  rw [← stalkIdeal_eq_map _ V y hy, ← stalkIdeal_eq_map _ V y hy,
    stalkIdeal_comap, stalkIdeal_comap, stalkIdeal_eq_map D W _ hu,
    stalkIdeal_eq_map J W _ hu]
  let _ := (f.stalkMap y).hom.toAlgebra
  have : Module.Flat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := Flat.stalkMap f y
  exact ⟨_, Ideal.mem_map_of_mem _ ha, regular_quotient_baseChange
    (R := X.presheaf.stalk (f y)) (Y.presheaf.stalk y) hr⟩

theorem preceding_comap (I : Fin g → X.IdealSheafData) (i : Fin g) (f : Y ⟶ X) :
    (preceding I i).comap f = preceding (fun j => (I j).comap f) i := by
  unfold preceding
  rw [comap_intersection]
  apply iSup_congr
  intro j
  by_cases h : j < i <;> simp [h]

theorem RegularCuts.comap (h : RegularCuts I) (f : Y ⟶ X) [Flat f] :
    RegularCuts (fun i => (I i).comap f) := by
  intro i
  rw [← preceding_comap]
  exact (h i).comap f

theorem FiniteCuts.comap (h : FiniteCuts I) (f : Y ⟶ X) [IsFinite f] :
    FiniteCuts (fun i => (I i).comap f) :=
  finite_support_comap f I h

variable {K : Type u} [Field K]

private theorem degree_over_congr {p q : X ⟶ Spec (.of K)} [IsProper p] [IsProper q]
    (he : p = q) (h : FiniteCuts I) :
    intersectionDegree p I h = intersectionDegree q I h := by
  subst q
  rfl

/-- The projection formula for a regular finite intersection. Only the source
needs a group law, used to choose the zero translating points. -/
theorem isMovedDegree_comap {A B : Over (Spec (.of K))} [IsProper A.hom] [IsProper B.hom]
    [PreconnectedSpace A.left] (G : PointLaw B) {D : Fin g → A.left.IdealSheafData}
    (hr : RegularCuts D) (hf : FiniteCuts D) (f : B ⟶ A) [IsFinite f.left] [Flat f.left]
    (y : A.left) :
    IsMovedDegree G (fun i => (D i).comap f.left)
      (intersectionDegree A.hom D hf * (f.left.finrank y : ℕ∞)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  rw [mul_comm, ← intersectionDegree_pullback_connected A.hom f.left D hf y,
    degree_over_congr (Over.w f) (hf.comap f.left)]
  exact isMovedDegree_of_regular G (hr.comap f.left).onCut (hf.comap f.left)

end MerelFD.Intersection

end

-- Intersection.TopLinearSystem
section

/-!
# Choosing regular intersections from a linear system

For each point we record the proper subspace of sections vanishing there.
Over an infinite field this permits avoidance of finitely many points,
including the associated points of the preceding cut.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

variable {X Y : Scheme.{u}} {g : ℕ}

section Sections

variable {K : Type u} [Field K] [Infinite K]
    {α : Type*} [AddCommGroup α] [Module K α]

/-- A section can avoid any finite collection of points. The points need
not be closed and the space of sections need not be finite dimensional. -/
theorem exists_section_avoiding (D : α → X.IdealSheafData) (bad : X → Submodule K α)
    (hne : ∀ x, bad x ≠ ⊤) (hbad : ∀ x a, a ∈ bad x ↔ x ∈ (D a).support)
    (P : Set X) (hp : P.Finite) :
    ∃ a : α, Disjoint P ((D a).support : Set X) := by
  have : Finite P := hp.to_subtype
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun x : P => bad x) (fun x => hne x)
  exact ⟨a, Set.disjoint_left.mpr fun x hx hx' => ha ⟨x, hx⟩ ((hbad x a).mpr hx')⟩

/-- Choose sections giving a regular finite cut. Avoiding one fixed point
at every stage guarantees that each chosen section has proper support. -/
theorem exists_regular_sections (p : X ⟶ Spec (.of K)) [IsProper p] [Nonempty X]
    (hdim : topologicalKrullDim X ≤ g)
    (D : α → X.IdealSheafData) (bad : X → Submodule K α)
    (hne : ∀ x, bad x ≠ ⊤) (hbad : ∀ x a, a ∈ bad x ↔ x ∈ (D a).support) :
    ∃ a : Fin g → α, (∀ i, ((D (a i)).support : Set X) ≠ Set.univ) ∧
      RegularCuts (fun i => D (a i)) ∧ FiniteCuts (fun i => D (a i)) := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let x : X := Classical.choice (inferInstance : Nonempty X)
  let S := {a : α // x ∉ (D a).support}
  have move (P : Set X) (hp : P.Finite) : ∃ a : S, Disjoint P ((D a.val).support : Set X) := by
    obtain ⟨a, ha⟩ := exists_section_avoiding D bad hne hbad (insert x P) (hp.insert x)
    exact ⟨⟨a, Set.disjoint_left.mp ha (Set.mem_insert x P)⟩,
      ha.mono_left (Set.subset_insert x P)⟩
  have : Nonempty S := (move ∅ Set.finite_empty).nonempty
  obtain ⟨a, hr, hf⟩ := exists_regular_cuts hdim (fun _ (s : S) => D s.val) (fun _ => move)
  refine ⟨fun i => (a i).val, ?_, hr, hf⟩
  intro i hi
  exact (a i).property (show x ∈ ((D (a i).val).support : Set X) by rw [hi]; exact Set.mem_univ _)

end Sections

/-- Proper support persists under a surjective pullback, in particular
under any finite flat surjective morphism. -/
theorem support_comap_ne_univ (f : Y ⟶ X) [Surjective f] {D : X.IdealSheafData}
    (hd : (D.support : Set X) ≠ Set.univ) :
    ((D.comap f).support : Set Y) ≠ Set.univ := by
  rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
  obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hd
  obtain ⟨y, rfl⟩ := f.surjective x
  exact Set.nonempty_compl.mp ⟨y, hx⟩

end MerelFD.Intersection

end
