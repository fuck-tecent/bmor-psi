import Conjectures.Erdos.MerelFrobeniusDegree.D12
import Conjectures.Erdos.MerelFrobeniusDegree.D10
import Conjectures.Erdos.MerelFrobeniusDegree.D11
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Multilinear.DFinsupp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Multilinear.Basic

-- Intersection.TopPencilDegree
section

/-!
# Independence of the sections used for a top product

Interpolate in a common local frame over the affine line. It is harmless if
a combination vanishes identically at an intermediate parameter. The degree
comparison only uses the two given endpoints.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u

variable {X Y : Scheme.{u}} {D E : X.IdealSheafData}

theorem Pencil.interpolate [AlgebraicGeometry.IsNoetherian X] (P : Pencil D E)
    (z : Γ(X, ⊤)) (s t : Y ⟶ X) (hs : s.appTop z = 0) (ht : t.appTop z = 1) :
    ∃ J : X.IdealSheafData, PrincipalStalks J ∧ J.comap s = D.comap s ∧
      J.comap t = E.comap t := by
  obtain ⟨J, hJ⟩ := exists_idealSheafData_of_stalks
    (fun x => Ideal.span {P.coeff z x}) (P.coeff_local z)
  refine ⟨J, fun x => ⟨_, hJ x⟩, stalkIdeal_ext fun y => ?_, stalkIdeal_ext fun y => ?_⟩
  · rw [stalkIdeal_comap, hJ, stalkIdeal_comap, P.first, Ideal.map_span,
      Set.image_singleton, P.map_coeff_zero hs, Ideal.map_span, Set.image_singleton]
  · rw [stalkIdeal_comap, hJ, stalkIdeal_comap, P.second, Ideal.map_span,
      Set.image_singleton, P.map_coeff_one ht, Ideal.map_span, Set.image_singleton]

variable {K : Type u} [Field K] {A B : Over (Spec (.of K))} [IsProper A.hom]

theorem exists_interpolating_ideal [LocallyOfFiniteType B.hom] [CompactSpace B.left]
    {D E : A.left.IdealSheafData} (hD : PrincipalStalks D)
    (h : D = E ∨ Nonempty (Pencil D E)) (s t : SectionPoint B) (z : Γ(B.left, ⊤))
    (hs : s.left.appTop z = 0) (ht : t.left.appTop z = 1) :
    ∃ J : (pullback A.hom B.hom).IdealSheafData, PrincipalStalks J ∧
      J.comap (parameterGraph A s) = D ∧ J.comap (parameterGraph A t) = E := by
  let q := pullback.fst A.hom B.hom
  have e (I : A.left.IdealSheafData) (c : SectionPoint B) :
      (I.comap q).comap (parameterGraph A c) = I := by
    rw [← Scheme.IdealSheafData.comap_comp, parameterGraph_fst, Scheme.IdealSheafData.comap_id]
  rcases h with rfl | h
  · exact ⟨D.comap q, hD.comap q, e D s, e D t⟩
  obtain ⟨P⟩ := h
  have := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.hom B.hom)
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd A.hom B.hom)
  have : AlgebraicGeometry.IsNoetherian (pullback A.hom B.hom) := ⟨⟩
  obtain ⟨J, hJ, he, he'⟩ := (P.comap q).interpolate _ _ _
    (parameterGraph_appTop_zero A s z hs) (parameterGraph_appTop_one A t z ht)
  exact ⟨J, hJ, he.trans (e D s), he'.trans (e E t)⟩

variable [IsAlgClosed K] {g : ℕ} (G : PointLaw A)

theorem isMovedDegree_pencil [PreconnectedSpace A.left]
    {I J : Fin g → A.left.IdealSheafData} (hp : ∀ i, PrincipalStalks (I i))
    (h : ∀ i, I i = J i ∨ Nonempty (Pencil (I i) (J i)))
    {d e : ℕ∞} (ha : IsMovedDegree G I d) (hb : IsMovedDegree G J e) : d = e := by
  obtain ⟨B, hB, hB', hc, s, t, z, hs, ht⟩ := exists_line_parameter K
  choose L hL h0 h1 using fun i => exists_interpolating_ideal (hp i) (h i) s t z hs ht
  apply isMovedDegree_deformation G s t L hL
  · rwa [funext h0]
  · rwa [funext h1]

theorem topProduct_pencil [IrreducibleSpace A.left] (hdim : topologicalKrullDim A.left ≤ g)
    {I J : Fin g → Movable A.left}
    (h : ∀ i, (I i).val = (J i).val ∨ Nonempty (Pencil (I i).val (J i).val)) :
    topProduct G hdim I = topProduct G hdim J :=
  Nat.cast_injective (R := ℕ∞) (isMovedDegree_pencil G (fun i => movable_principal (I i)) h
    (topProduct_spec G hdim I) (topProduct_spec G hdim J))

end MerelFD.Intersection

end

-- Intersection.TopProduct
section

/-!
# The top intersection number of a generated system

Pick the hyperplanes before pulling them back. They are allowed to have
a different zero scheme from the distinguished representative. The pencil
comparison converts the numerical result to that representative on both
sides, so the finite map need not commute with translations.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u v

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Over (Spec (.of K))}
    [IsProper A.hom] [IrreducibleSpace A.left] {g : ℕ}
    (G : PointLaw A) (hdim : topologicalKrullDim A.left ≤ g)

/-- A system of sections of the same bundle with no common zero.
The ambient space of sections can have any dimension. -/
structure GeneratedSystem (H : Movable A.left) (α : Type v) [AddCommGroup α] [Module K α] where
  ideals : α → A.left.IdealSheafData
  bad : A.left → Submodule K α
  proper : ∀ x, bad x ≠ ⊤
  vanishes : ∀ x a, a ∈ bad x ↔ x ∈ (ideals a).support
  sections : ∀ a, Nonempty (Pencil H.val (ideals a))

variable {α : Type v} [AddCommGroup α] [Module K α]

theorem topProduct_projection (H : Movable A.left) (L : GeneratedSystem (A := A) H α)
    (f : A ⟶ A) [IsFinite f.left] [Flat f.left] (y : A.left)
    (hf : ((H.val.comap f.left).support : Set A.left) ≠ Set.univ) :
    let J : Movable A.left := ⟨H.val.comap f.left, (movable_principal H).comap _, hf⟩
    topProduct G hdim (fun _ => J) =
      topProduct G hdim (fun _ => H) * f.left.finrank y := by
  intro J
  obtain ⟨a, _, hr, hfin⟩ :=
    exists_regular_sections A.hom hdim L.ideals L.bad L.proper L.vanishes
  have e := isMovedDegree_pencil G (fun _ : Fin g => movable_principal H)
    (J := fun i => L.ideals (a i)) (fun i => Or.inr (L.sections _))
    (topProduct_spec G hdim (fun _ => H)) (isMovedDegree_of_regular G hr.onCut hfin)
  have ep := isMovedDegree_pencil G (fun _ : Fin g => movable_principal J)
    (J := fun i => (L.ideals (a i)).comap f.left)
    (fun i => Or.inr ((L.sections _).map (fun P => P.comap f.left)))
    (topProduct_spec G hdim (fun _ => J)) (isMovedDegree_comap G hr hfin f y)
  apply Nat.cast_injective (R := ℕ∞)
  rw [Nat.cast_mul, ep, e]

/-- A representative for the pulled-back bundle may be chosen independently
of the section used in computing the intersection on the target. -/
theorem topProduct_projection_pencil (H : Movable A.left) (L : GeneratedSystem (A := A) H α)
    (f : A ⟶ A) [IsFinite f.left] [Flat f.left] [Surjective f.left] (y : A.left)
    (J : Movable A.left) (hJ : Nonempty (Pencil J.val (H.val.comap f.left))) :
    topProduct G hdim (fun _ => J) =
      topProduct G hdim (fun _ => H) * f.left.finrank y := by
  have hs := support_comap_ne_univ f.left (movable_support H)
  exact (topProduct_pencil G hdim (fun _ => Or.inr hJ)).trans
    (topProduct_projection G hdim H L f y hs)

end MerelFD.Intersection

end

-- Intersection.NormalizedClass
section

/-!
# Numerical classes from top intersections

Record an equation by its intersection numbers in every slot with all
possible other equations. The pencil comparison factors this construction
through changes of section. Only restrictions to small families of tests
will be needed for the normalized form.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Over (Spec (.of K))}
    [IsProper A.hom] [IrreducibleSpace A.left] {g : ℕ}
    (G : PointLaw A) (hdim : topologicalKrullDim A.left ≤ g)

noncomputable def intersectionClass (L : Movable A.left) :
    Fin g → (Fin g → Movable A.left) → ℚ :=
  fun i a => topProduct G hdim (Function.update a i L)

theorem intersectionClass_mul (L M : Movable A.left) :
    intersectionClass G hdim (L * M) =
      intersectionClass G hdim L + intersectionClass G hdim M := by
  funext i a
  simp only [intersectionClass, topProduct_mul, Nat.cast_add, Pi.add_apply]

theorem intersectionClass_one : intersectionClass G hdim 1 = 0 := by
  funext i a
  simp only [intersectionClass, topProduct_one, Nat.cast_zero, Pi.zero_apply]

theorem intersectionClass_pow (L : Movable A.left) (n : ℕ) :
    intersectionClass G hdim (L ^ n) = (n : ℚ) • intersectionClass G hdim L := by
  induction n with
  | zero => rw [pow_zero, intersectionClass_one, Nat.cast_zero, zero_smul]
  | succ n ih =>
    rw [pow_succ, intersectionClass_mul, ih, Nat.cast_succ, add_smul, one_smul]

theorem intersectionClass_pencil {L M : Movable A.left} (h : Nonempty (Pencil L.val M.val)) :
    intersectionClass G hdim L = intersectionClass G hdim M := by
  funext i a
  unfold intersectionClass
  apply congrArg Nat.cast
  apply topProduct_pencil
  intro j
  rcases eq_or_ne j i with rfl | e
  · rw [Function.update_self, Function.update_self]
    exact Or.inr h
  · rw [Function.update_of_ne e, Function.update_of_ne e]
    exact Or.inl rfl

theorem topProduct_eq_of_class {L M : Fin g → Movable A.left}
    (h : ∀ i, intersectionClass G hdim (L i) = intersectionClass G hdim (M i)) :
    topProduct G hdim L = topProduct G hdim M := by
  classical
  let F (s : Finset (Fin g)) (i : Fin g) := if i ∈ s then M i else L i
  have aux (s : Finset (Fin g)) : topProduct G hdim L = topProduct G hdim (F s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : F ∅ = L := by funext i; simp [F]
      rw [he]
    | @insert i s hi ih =>
      have he : Function.update (F s) i (L i) = F s := by
        rw [show L i = F s i by simp [F, hi]]
        exact Function.update_eq_self _ _
      have he' : Function.update (F s) i (M i) = F (insert i s) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [F]
        · simp [F, hj]
      refine ih.trans ?_
      have e := congrFun (congrFun (h i) i) (F s)
      simp only [intersectionClass, he, he', Nat.cast_inj] at e
      exact e
  have ht : F Finset.univ = M := by funext i; simp [F]
  exact (aux _).trans (congrArg (topProduct G hdim) ht)

end MerelFD.Intersection

end

-- Intersection.NormalizedSpan
section

/-!
# The span of tests in every argument

Represent each symbol by all values obtained by inserting it into one
slot of a tuple. A basis selected from these vectors suffices to define the
form. Varying the slots one at a time verifies all the prescribed values.
-/

namespace MerelFD.Intersection

open Function

private theorem extend_basis_tuple {W B : Type} [AddCommGroup W] [Module ℚ W]
    (b : Module.Basis B ℚ W) {g : ℕ} (v : (Fin g → B) → ℚ) :
    ∃ T : (Fin g → W) →ₘₗ[ℚ] ℚ, ∀ a, T (b ∘ a) = v a := by
  classical
  let e := b.repr.trans (finsuppLequivDFinsupp ℚ)
  let u (a : Fin g → B) := MultilinearMap.mkPiRing ℚ (Fin g) (v a)
  let M := MultilinearMap.fromDFinsuppEquiv (fun _ : Fin g => B) (RingHom.id ℚ)
    (M := fun _ _ => ℚ) u
  refine ⟨M.compLinearMap (fun _ => e.toLinearMap), fun a => ?_⟩
  have hb (j : B) : e (b j) = DFinsupp.single j 1 := by
    simp [e, Finsupp.toDFinsupp_single]
  change M (fun i => e (b (a i))) = v a
  simp_rw [hb]
  have hu := MultilinearMap.fromDFinsuppEquiv_single (κ := fun _ : Fin g => B)
    (σ := RingHom.id ℚ) (M := fun _ _ => ℚ) (N := ℚ) u a (fun _ => 1)
  exact hu.trans (by simp [u])

private theorem extend_test_values {W B S : Type} [AddCommGroup W] [Module ℚ W]
    {g : ℕ} (t : (Fin g → S) → ℚ) (D : S → W)
    (L : W →ₗ[ℚ] (Fin g → (Fin g → S) → ℚ))
    (hL : ∀ s i a, L (D s) i a = t (update a i s))
    (b : Module.Basis B ℚ W) (j : B → S) (hb : ∀ k, D (j k) = b k)
    (T : (Fin g → W) →ₘₗ[ℚ] ℚ)
    (ht : ∀ a : Fin g → B, T (b ∘ a) = t (j ∘ a)) :
    ∀ a : Fin g → S, T (D ∘ a) = t a := by
  have H (F : Finset (Fin g)) (a : Fin g → S)
      (ha : ∀ i, i ∉ F → ∃ k, j k = a i) : T (D ∘ a) = t a := by
    induction F using Finset.induction_on generalizing a with
    | empty =>
      choose w hw using fun i => ha i (Finset.notMem_empty i)
      have hw' : j ∘ w = a := funext hw
      have hD : D ∘ a = b ∘ w := funext fun i => by
        change D (a i) = b (w i)
        rw [← hw, hb]
      rw [hD, ht, hw']
    | @insert i F _ ih =>
      let l : W →ₗ[ℚ] ℚ := (LinearMap.proj a).comp ((LinearMap.proj i).comp L)
      have he : T.toLinearMap (D ∘ a) i = l := by
        apply b.ext
        intro k
        rw [← hb]
        change T (update (D ∘ a) i (D (j k))) = L (D (j k)) i a
        rw [← comp_update, hL]
        apply ih
        intro p hp
        by_cases h : p = i
        · subst p
          exact ⟨k, by simp⟩
        rw [update_of_ne h]
        exact ha p (by simp [h, hp])
      have he' := DFunLike.congr_fun he (D (a i))
      change T (update (D ∘ a) i ((D ∘ a) i)) = L (D (a i)) i a at he'
      rwa [update_eq_self, hL, update_eq_self] at he'
  exact fun a => H Finset.univ a (by simp)

/-- Every rational tuple function is the restriction of a multilinear
form to its test vectors. The ambient vectors are separated by tests. -/
theorem exists_test_form {S : Type} {g : ℕ} (t : (Fin g → S) → ℚ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (D : S → W)
      (T : (Fin g → W) →ₘₗ[ℚ] ℚ)
      (L : W →ₗ[ℚ] (Fin g → (Fin g → S) → ℚ)),
      Function.Injective L ∧
      (∀ s i a, L (D s) i a = t (Function.update a i s)) ∧
      (∀ a : Fin g → S, T (D ∘ a) = t a) := by
  let E (s : S) (i : Fin g) (a : Fin g → S) := t (update a i s)
  obtain ⟨B, j, _, hspan, hli⟩ := exists_linearIndependent' ℚ E
  let W := Submodule.span ℚ (Set.range (E ∘ j))
  let D (s : S) : W := ⟨E s, by
    unfold W
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self s)⟩
  let b := Module.Basis.span hli
  have hb (k : B) : D (j k) = b k := Subtype.ext (Module.Basis.coe_span_apply hli k).symm
  obtain ⟨T, ht⟩ := extend_basis_tuple b (fun a => t (j ∘ a))
  exact ⟨W, inferInstance, inferInstance, D, T, W.subtype, Subtype.val_injective,
    fun _ _ _ => rfl, extend_test_values t D W.subtype (fun _ _ _ => rfl) b j hb T ht⟩

end MerelFD.Intersection

end

-- Intersection.NormalizedExpansion
section

/-!
# Normalizing the diagonal of a multilinear form

Group the expansion by the number of coordinates occupied by the second
vector. No symmetry is required of the form.
-/

namespace MerelFD.Intersection

open Finset

/-- The normalized diagonal is homogeneous and has leading coefficient one.
Each remaining coefficient sums the contributions of all subsets of a fixed size. -/
theorem diagonal_expansion {W : Type*} [AddCommGroup W] [Module ℚ W] {g : ℕ}
    (T : (Fin g → W) →ₘₗ[ℚ] ℚ)
    (a : W) (ha : T (fun _ => a) ≠ 0) (b : W) :
    ∃ c : Fin g → ℚ, ∀ u v : ℚ, T (fun _ => u • a + v • b) / T (fun _ => a) =
      u ^ g + ∑ i : Fin g, c i * (u ^ (g - (i.val + 1)) * v ^ (i.val + 1)) := by
  let t (s : Finset (Fin g)) := T (s.piecewise (fun _ => b) (fun _ => a))
  let d (k : ℕ) := (∑ s ∈ univ.powersetCard k, t s) / T (fun _ => a)
  have hzero : d 0 = 1 := by simp [d, t, powersetCard_zero, ha]
  refine ⟨fun i => d (i.val + 1), ?_⟩
  intro u v
  have term (s : Finset (Fin g)) :
      T (s.piecewise (fun _ => v • b) (fun _ => u • a)) =
        t s * (u ^ (g - s.card) * v ^ s.card) := by
    have hsmul : s.piecewise (fun _ => v • b) (fun _ => u • a) =
        fun i => (s.piecewise (fun _ => v) (fun _ => u) i) •
          (s.piecewise (fun _ => b) (fun _ => a) i) := by
      funext i
      by_cases h : i ∈ s <;> simp [h]
    rw [hsmul, T.map_smul_univ]
    simp only [RingHom.id_apply, prod_piecewise, univ_inter, prod_const,
      card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_comm (v ^ s.card), mul_comm]
  calc
    _ = ∑ k ∈ range (g + 1), d k * (u ^ (g - k) * v ^ k) := by
      have hadd : (fun _ : Fin g => u • a + v • b) =
          (fun _ => v • b) + (fun _ => u • a) := funext fun _ => add_comm _ _
      rw [hadd, T.map_add_univ, ← powerset_univ, sum_powerset, card_univ,
        Fintype.card_fin, sum_div]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [d]
      rw [div_mul_eq_mul_div₀, sum_mul]
      apply congrArg (· / T (fun _ => a))
      refine sum_congr rfl fun s hs => ?_
      rw [term, (mem_powersetCard.mp hs).2]
    _ = _ := by
      rw [sum_range_succ', Finset.sum_range, hzero, Nat.sub_zero, pow_zero, mul_one, one_mul, add_comm]

end MerelFD.Intersection

end
