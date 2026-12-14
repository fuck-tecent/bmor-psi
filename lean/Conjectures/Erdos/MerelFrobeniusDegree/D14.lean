import Conjectures.Erdos.MerelFrobeniusDegree.D13
import Conjectures.Erdos.MerelFrobeniusDegree.D04
import Conjectures.Erdos.MerelFrobeniusDegree.D05
import Conjectures.Erdos.MerelFrobeniusDegree.D12
import Conjectures.Erdos.MerelFrobeniusDegree.D09
import Mathlib.FieldTheory.Finite.Basic

-- Intersection.NormalizedForm
section

/-!
# A small rational space of numerical pullback classes

Use only the intersection tests indexed by the original morphisms.
The multilinear form is defined on their span. In particular the ambient
universe of the scheme, sections and ideals does not enter the answer.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Over (Spec (.of K))}
    [IsProper A.hom] [IrreducibleSpace A.left] {g : ℕ}
    (G : PointLaw A) (hdim : topologicalKrullDim A.left ≤ g)
    {S : Type} [AddCommGroup S]

theorem normalized_form (m : S → Movable A.left) (e : S) (q : ℕ) (F : ℕ → S)
    (hp : 0 < topProduct G hdim (fun _ => m e))
    (hz : intersectionClass G hdim (m 0) = 0)
    (hs : ∀ f, intersectionClass G hdim (m (-f)) = intersectionClass G hdim (m f))
    (hc : ∀ f, intersectionClass G hdim (m (f + e)) + intersectionClass G hdim (m (f - e)) =
      intersectionClass G hdim (m f) + intersectionClass G hdim (m f) +
      (intersectionClass G hdim (m e) + intersectionClass G hdim (m e)))
    (hf : ∀ r, intersectionClass G hdim (m (F r)) =
      (q : ℚ)^r • intersectionClass G hdim (m e)) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (D : S → W) (V : W → ℚ),
      D 0 = 0 ∧ (∀ f, D (-f) = D f) ∧
      (∀ f, D (f + e) + D (f - e) = D f + D f + (D e + D e)) ∧
      (∀ r : ℕ, D (F r) = (q : ℚ)^r • D e) ∧
      (∀ B : W, ∃ c : Fin g → ℚ, ∀ u v : ℚ, V (u • D e + v • B) =
        u ^ g + ∑ i : Fin g, c i * (u ^ (g - (i.val + 1)) * v ^ (i.val + 1))) ∧
      (∀ f, V (D f) = (topProduct G hdim (fun _ => m f) : ℚ) /
        topProduct G hdim (fun _ => m e)) := by
  let t (a : Fin g → S) : ℚ := topProduct G hdim (m ∘ a)
  obtain ⟨W, hW, hQ, D, T, L, hinj, hD, hT⟩ := exists_test_form t
  have htest (f : S) (i : Fin g) (a : Fin g → S) :
      L (D f) i a = intersectionClass G hdim (m f) i (m ∘ a) := by
    rw [hD]
    have he : m ∘ Function.update a i f = Function.update (m ∘ a) i (m f) := by
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    unfold t intersectionClass
    rw [he]
  have diag (f : S) : T (fun _ => D f) = topProduct G hdim (fun _ => m f) :=
    hT (fun _ => f)
  have hn : T (fun _ => D e) ≠ 0 := by
    rw [diag]
    exact Nat.cast_ne_zero.mpr hp.ne'
  refine ⟨W, hW, hQ, D, fun w => T (fun _ => w) / T (fun _ => D e),
    hinj ?_, fun f => hinj ?_, fun f => hinj ?_, fun r => hinj ?_, diagonal_expansion T (D e) hn, ?_⟩
  · funext i a
    rw [htest, hz, map_zero]
    rfl
  · funext i a
    rw [htest, htest, hs]
  · funext i a
    simp only [map_add, Pi.add_apply, htest]
    exact congrFun (congrFun (hc f) i) (m ∘ a)
  · funext i a
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, htest, htest, hf]
    rfl
  · intro f
    simp only [diag]

end MerelFD.Intersection

end

-- Intersection.NormalizedGeometry
section

/-!
# Sufficient geometric input to the degree construction

A is the group on which the actual sections live. S indexes the maps over
the original field. The supplied equalities are comparisons of two sections
in a common frame, not assumptions about degrees or fibre ranks.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry

universe u v

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Over (Spec (.of K))}
    [IsProper A.hom] [IrreducibleSpace A.left] {g : ℕ}
    {S : Type} [AddCommGroup S]

/-- Geometric input, independent of both the rank function and the expected
polynomial. The last two conditions compare the two sides of symmetry and of
the parallelogram relation. -/
structure PolarizedFamily (e : S) (f : S → (A ⟶ A)) (m : S → Movable A.left)
    (α : Type v) [AddCommGroup α] [Module K α] where
  system : GeneratedSystem (A := A) (m e) α
  affine : IsAffineOpen (m e).val.support.compl
  pull : ∀ s, Nonempty (Pencil (m s).val ((m e).val.comap (f s).left))
  at_zero : Nonempty (Pencil (m 0).val (1 : Movable A.left).val)
  even : ∀ s, Nonempty (Pencil (m (-s)).val (m s).val)
  parallelogram : ∀ s, Nonempty (Pencil
    (m (s + e) * m (s - e) : Movable A.left).val
    (m s * m s * (m e * m e) : Movable A.left).val)

variable {α : Type v} [AddCommGroup α] [Module K α] (G : PointLaw A)
    (hdim : topologicalKrullDim A.left = g)

include G hdim in
theorem normalized_geometry (e : S) (f : S → (A ⟶ A)) (m : S → Movable A.left)
    (L : PolarizedFamily (A := A) e f m α) (q : ℕ) (F : ℕ → S)
    (hF : ∀ r, (m e).val.comap (f (F r)).left = (m e).val ^ (q ^ r)) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (D : S → W) (V : W → ℚ),
      D 0 = 0 ∧ (∀ s, D (-s) = D s) ∧
      (∀ s, D (s + e) + D (s - e) = D s + D s + (D e + D e)) ∧
      (∀ r : ℕ, D (F r) = (q : ℚ)^r • D e) ∧
      (∀ B : W, ∃ c : Fin g → ℚ, ∀ u v : ℚ, V (u • D e + v • B) =
        u ^ g + ∑ i : Fin g, c i * (u ^ (g - (i.val + 1)) * v ^ (i.val + 1))) ∧
      (∀ s, IsFinite (f s).left → Flat (f s).left → Surjective (f s).left →
        ∀ y : A.left, V (D s) = ((f s).left.finrank y : ℚ)) := by
  have hp := topProduct_pos G hdim.le (fun _ => m e) hdim.ge (fun _ => L.affine)
  have hz := (intersectionClass_pencil G hdim.le (L := m 0) (M := 1) L.at_zero).trans
    (intersectionClass_one G hdim.le)
  have hs (s : S) := intersectionClass_pencil G hdim.le (L := m (-s)) (M := m s) (L.even s)
  have hc (s : S) := intersectionClass_pencil G hdim.le (L := m (s + e) * m (s - e))
    (M := m s * m s * (m e * m e)) (L.parallelogram s)
  simp only [intersectionClass_mul] at hc
  have hf (r : ℕ) : intersectionClass G hdim.le (m (F r)) =
      (q : ℚ)^r • intersectionClass G hdim.le (m e) := by
    have h := L.pull (F r)
    rw [hF r] at h
    rw [intersectionClass_pencil G hdim.le (L := m (F r)) (M := m e ^ (q ^ r)) h,
      intersectionClass_pow, Nat.cast_pow]
  obtain ⟨W, hW, hQ, D, V, h0, h1, h2, h3, h4, hd⟩ :=
    normalized_form G hdim.le m e q F hp hz hs hc hf
  refine ⟨W, hW, hQ, D, V, h0, h1, h2, h3, h4, ?_⟩
  intro s hfin hflat hsurj y
  rw [hd, topProduct_projection_pencil G hdim.le (m e) L.system (f s) y (m s) (L.pull s),
    Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp.ne')]

end MerelFD.Intersection

end

-- Intersection.NormalizedDegree
section

/-!
# The normalized degree interface for finite-field endomorphisms

The remaining input contains a descended representative of the polarization,
an affine-complement system and comparisons in local frames. Its definition
mentions neither the dimension nor a Frobenius map. The conclusion expands
the mixed polynomial in the main file definitionally.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {K : Type} [Field K] {X : Over (Spec (.of K))}
    [IsProper X.hom] [GeometricallyConnected X.hom]

/-- Data to be provided by the line bundle construction and the cube identity. -/
def HasPolarization (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (G : PointLaw X) : Prop :=
  let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let A := (Over.pullback k).obj X
  let _ : IrreducibleSpace A.left := baseChange_irreducible k G
  let _ : IsProper A.hom := baseChange_proper k X
  let _ := G.group X
  ∃ (H : X.left.IdealSheafData) (_ : PrincipalStalks H)
    (m : (X ⟶ X) → Movable A.left) (α : Type) (_ : AddCommGroup α) (_ : Module Ω α),
      (m (𝟙 X)).val = H.comap (pullback.fst X.hom k) ∧
      Nonempty (PolarizedFamily (A := A) (𝟙 X) (fun f => (Over.pullback k).map f) m α)

variable [Fintype K] {g : ℕ}

/-- The output has the same type as the expanded main-file pullback data. -/
theorem normalized_degree (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra.IsIntegral K Ω] (G : PointLaw X) (hdim : topologicalKrullDim X.left = g)
    (F : X ⟶ X) (hF : ∀ (H : X.left.IdealSheafData), PrincipalStalks H → ∀ r : ℕ,
      let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
      (H.comap (pullback.fst X.hom k)).comap ((Over.pullback k).map (End.of F ^ r).asHom).left =
        H.comap (pullback.fst X.hom k) ^ (Fintype.card K ^ r)) (y : X.left)
    (h : HasPolarization Ω G) :
    let _ := G.group X
    let e := (𝟙 X : X ⟶ X)
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W) (D : (X ⟶ X) → W) (V : W → ℚ),
      D 0 = 0 ∧
      (∀ f, D (-f) = D f) ∧
      (∀ f, D (f + e) + D (f - e) = D f + D f + (D e + D e)) ∧
      (∀ r : ℕ, D (End.of F ^ r).asHom = (Fintype.card K : ℚ)^r • D e) ∧
      (∀ B : W, ∃ c : Fin g → ℚ, ∀ u v : ℚ, V (u • D e + v • B) =
        u ^ g + ∑ i : Fin g, c i * (u ^ (g - (i.val + 1)) * v ^ (i.val + 1))) ∧
      (∀ f : X ⟶ X, IsFinite f.left ∧ Etale f.left →
        V (D f) = (f.left.finrank y : ℚ)) := by
  let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let A := (Over.pullback k).obj X
  have : IrreducibleSpace A.left := baseChange_irreducible k G
  have : IsProper A.hom := baseChange_proper k X
  let _ := G.group X
  obtain ⟨H, hH, m, α, hα, hΩ, hm, hL⟩ := h
  obtain ⟨L⟩ := hL
  have he (r : ℕ) : (m (𝟙 X)).val.comap
      ((Over.pullback k).map (End.of F ^ r).asHom).left =
      (m (𝟙 X)).val ^ (Fintype.card K ^ r) := by
    rw [hm]
    exact hF H hH r
  obtain ⟨W, hW, hQ, D, V, hz, hs, hc, hq, hv, hd⟩ :=
    normalized_geometry (baseChangeLaw G k) (dim_baseChange_eq Ω (A := X) hdim)
      (𝟙 X) (fun f => (Over.pullback k).map f) m L (Fintype.card K)
      (fun r => (End.of F ^ r).asHom) he
  refine ⟨W, hW, hQ, D, V, hz, hs, hc, hq, hv, ?_⟩
  rintro f ⟨hf, het⟩
  obtain ⟨hfin, hflat, hsurj, hr⟩ := baseChange_endomorphism k f
  let z := Classical.choice (inferInstance : Nonempty A.left)
  exact (hd f hfin hflat hsurj z).trans (congrArg Nat.cast (hr y z))

end MerelFD.Intersection

end

-- Intersection.NormalizedFrobenius
section

/-!
# Pulling back a principal equation by Frobenius

Pass from Frobenius on affine charts to the spectrum of each local ring.
After extending the base the result concerns equations pulled back from
the original scheme.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

section Powers

variable {X Y : Scheme.{u}}

theorem stalkIdeal_pow (D : X.IdealSheafData) (n : ℕ) (x : X) :
    stalkIdeal (D ^ n) x = stalkIdeal D x ^ n := by
  simp only [stalkIdeal, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Ideal.map_pow]

/-- Ideal powers commute with arbitrary scheme-theoretic pullback. -/
theorem comap_pow (D : X.IdealSheafData) (n : ℕ) (f : Y ⟶ X) :
    (D ^ n).comap f = D.comap f ^ n := by
  apply stalkIdeal_ext
  intro y
  rw [stalkIdeal_comap, stalkIdeal_pow, Ideal.map_pow, stalkIdeal_pow, stalkIdeal_comap]

end Powers

variable {K : Type u} [Field K] [Fintype K] {X : Over (Spec (.of K))} (F : X ⟶ X)

/-- The q-th power action on each local ring, expressed without transporting
along an equality of points. -/
def FrobeniusOnStalks : Prop :=
  ∀ x : X.left, ∃ t : X.left.presheaf.stalk x ⟶ X.left.presheaf.stalk x,
    (∀ a, t a = a ^ Fintype.card K) ∧
      X.left.fromSpecStalk x ≫ F.left = Spec.map t ≫ X.left.fromSpecStalk x

/-- The affine description of Frobenius suffices to verify its action on stalks. -/
theorem frobeniusOnStalks_of_affine
    (hf : ∀ {R : CommRingCat.{u}} (j : Spec R ⟶ X.left) [IsOpenImmersion j],
      j ≫ F.left =
        let _ : Algebra K R := (Spec.preimage (j ≫ X.hom)).hom.toAlgebra
        Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom K R).toRingHom) ≫ j) :
    FrobeniusOnStalks F := by
  intro x
  let _ : Algebra K (X.left.presheaf.stalk x) :=
    (Spec.preimage (X.left.fromSpecStalk x ≫ X.hom)).hom.toAlgebra
  let t := CommRingCat.ofHom (FiniteField.frobeniusAlgHom K (X.left.presheaf.stalk x)).toRingHom
  refine ⟨t, fun _ => rfl, ?_⟩
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.left.Opens) from Set.mem_univ _)
  let _ : Algebra K Γ(X.left, U) := (Spec.preimage (hU.fromSpec ≫ X.hom)).hom.toAlgebra
  let s := CommRingCat.ofHom (FiniteField.frobeniusAlgHom K Γ(X.left, U)).toRingHom
  let φ := X.left.presheaf.germ U x hx
  have hj : hU.fromSpec ≫ F.left = Spec.map s ≫ hU.fromSpec := hf hU.fromSpec
  have he : s ≫ φ = φ ≫ t := by
    ext a
    exact map_pow φ.hom a (Fintype.card K)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk, Category.assoc,
    hj, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, he]

variable (hF : FrobeniusOnStalks F)

include hF in
/-- The Frobenius morphism fixes the underlying points over the finite field. -/
theorem frobenius_fixes_point (x : X.left) : F.left x = x := by
  obtain ⟨t, ht, he⟩ := hF x
  have : IsLocalHom t.hom := by
    constructor
    intro a ha
    change IsUnit (t a) at ha
    rw [ht] at ha
    exact (isUnit_pow_iff (Fintype.card_pos (α := K)).ne').mp ha
  calc
    F.left x = (X.left.fromSpecStalk x ≫ F.left)
        (IsLocalRing.closedPoint (X.left.presheaf.stalk x)) :=
      congrArg F.left (Scheme.fromSpecStalk_closedPoint (x := x)).symm
    _ = x := by
      rw [he]
      exact (congrArg (X.left.fromSpecStalk x) (Spec_closedPoint (f := t))).trans
        (Scheme.fromSpecStalk_closedPoint (x := x))

private theorem map_stalkIdeal_frob (D : X.left.IdealSheafData) (hD : PrincipalStalks D)
    (x y : X.left) (φ : X.left.presheaf.stalk y ⟶ X.left.presheaf.stalk x) (he : y = x)
    (t : X.left.presheaf.stalk x ⟶ X.left.presheaf.stalk x) (ht : ∀ a, t a = a ^ Fintype.card K)
    (hφ : Spec.map φ ≫ X.left.fromSpecStalk y = Spec.map t ≫ X.left.fromSpecStalk x) :
    (stalkIdeal D y).map φ.hom = stalkIdeal D x ^ Fintype.card K := by
  subst y
  have hmap : φ = t := Spec.map_injective ((cancel_mono (X.left.fromSpecStalk x)).mp hφ)
  obtain ⟨a, ha⟩ := hD x
  rw [hmap, ha, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
  exact congrArg (fun z => Ideal.span ({z} : Set (X.left.presheaf.stalk x))) (ht a)

include hF

/-- A stalkwise principal ideal defined over the ground field pulls back to
its ordinary q-th power, with q the cardinality of the field. -/
theorem comap_frobenius (D : X.left.IdealSheafData) (hD : PrincipalStalks D) :
    D.comap F.left = D ^ Fintype.card K := by
  apply stalkIdeal_ext
  intro x
  rw [stalkIdeal_comap, stalkIdeal_pow]
  obtain ⟨t, ht, he⟩ := hF x
  exact map_stalkIdeal_frob D hD x (F.left x) (F.left.stalkMap x)
    (frobenius_fixes_point F hF x) t ht
    ((Scheme.SpecMap_stalkMap_fromSpecStalk F.left).trans he)

theorem comap_frobenius_pow (D : X.left.IdealSheafData) (hD : PrincipalStalks D) (r : ℕ) :
    D.comap (End.of F ^ r).asHom.left = D ^ (Fintype.card K ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, pow_one]
    exact Scheme.IdealSheafData.comap_id D
  | succ r ih =>
    rw [pow_succ' (End.of F), End.mul_asHom, Over.comp_left, Scheme.IdealSheafData.comap_comp]
    change (D.comap F.left).comap (End.of F ^ r).asHom.left = _
    rw [comap_frobenius F hF D hD, comap_pow, ih, ← pow_mul, ← pow_succ]

/-- Base change of the iterated ground-field Frobenius on a descended
equation. This applies to every field extension, including an algebraic closure. -/
theorem comap_frobenius_pow_baseChange (D : X.left.IdealSheafData) (hD : PrincipalStalks D)
    (r : ℕ) {T : Scheme.{u}} (k : T ⟶ Spec (.of K)) :
    (D.comap (pullback.fst X.hom k)).comap ((Over.pullback k).map (End.of F ^ r).asHom).left =
      D.comap (pullback.fst X.hom k) ^ (Fintype.card K ^ r) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← (baseChange_map_square k (End.of F ^ r).asHom).w,
    Scheme.IdealSheafData.comap_comp, comap_frobenius_pow F hF D hD r, comap_pow]

end MerelFD.Intersection

end
