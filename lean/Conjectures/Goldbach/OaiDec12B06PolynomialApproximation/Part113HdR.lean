import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part040Analytic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part076Words
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part012Arrow
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part011Residue
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part021Reduced
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part045Criterion
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part055StrictBasis
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part107StrictSmooth
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part112SecInto

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.Scheme.Smooth
section

/-! # Smooth affine curves: ring/scheme bridge -/

section

open KaehlerDifferential Module
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Sp

variable (R A R' A' : Type u) [CommRing R] [CommRing A] [CommRing R'] [CommRing A']

private lemma finrank_tensor_congr [Algebra R A] [Algebra R A']
    (e : A ≃ₐ[R] A') (M : Type u) [AddCommGroup M] [Module R M] :
    finrank A (A ⊗[R] M) = finrank A' (A' ⊗[R] M) := by
  apply congrArg Cardinal.toNat
  let E := TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R M)
  refine rank_eq_of_equiv_equiv e E.toAddEquiv e.bijective ?_
  intro a x
  change E (a • x) = e a • E x
  induction x with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul b m => simp [E, TensorProduct.smul_tmul']

private lemma change_left [Algebra R R'] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    [Algebra.FormallyUnramified R R'] :
    finrank A Ω[A⁄R] = finrank A Ω[A⁄R'] := by
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    (KaehlerDifferential.map R R' A A) ⟨?_, map_surjective R R' A⟩)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (exact_mapBaseChange_map R R' A x).mp hx
  rw [show y = 0 from Subsingleton.elim .., map_zero]

lemma rdim_map [Algebra R A] (x : Sp A) :
    (Sp.map (algebraMap R A)).rdim x = rankAtStalk (R := A) Ω[A⁄R] x := by
  let f := Sp.map (algebraMap R A)
  let y := f x
  let Ax := (Sp A).Os x
  let Ry := (Sp R).Os y
  let fx : Ry →+* Ax := f.mapOs x
  let : Algebra A Ax := ((Sp A).ptOs x).toRingHom.toAlgebra
  let : Algebra R Ry := ((Sp R).ptOs y).toRingHom.toAlgebra
  let : Algebra Ry Ax := fx.toAlgebra
  let : Algebra R Ax := ((algebraMap A Ax).comp (algebraMap R A)).toAlgebra
  let : IsScalarTower R A Ax := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower R Ry Ax := IsScalarTower.of_algebraMap_eq fun r => by
    change ((Sp A).ptOs x).toRingHom (algebraMap R A r) = f.spCoord r x
    rw [Scheme.Hom.spCoord_apply]
    dsimp only [f]
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  have : (x.asIdeal : Ideal A).IsPrime := PrimeSpectrum.isPrime x
  have : (y.asIdeal : Ideal R).IsPrime := PrimeSpectrum.isPrime y
  have : IsLocalization (x.asIdeal : Ideal A).primeCompl Ax := isLocalization_ptOs x
  have : IsLocalization (y.asIdeal : Ideal R).primeCompl Ry := isLocalization_ptOs y
  have hA : Algebra.FormallyEtale A Ax := .of_isLocalization x.asIdeal.primeCompl
  have hR : Algebra.FormallyEtale R Ry := .of_isLocalization y.asIdeal.primeCompl
  erw [rankAtStalk_eq_finrank_tensorProduct]
  change finrank Ax Ω[Ax⁄Ry] = _
  rw [← change_left R Ax Ry,
    ← (tensorKaehlerEquivOfFormallyEtale R A Ax).finrank_eq]
  exact finrank_tensor_congr A _ _ { osEquiv x with commutes' := osEquiv_ptOs x } _

end AlgebraicGeometry.Sp

namespace OAI.NumberTheory.Transcendence.Curves
open AlgebraicGeometry SFT

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

lemma smoothCurve_iff_sp :
    SmoothCurve k A ↔ Smooth (Sp.map (algebraMap k A)) ∧
      ∀ x, (Sp.map (algebraMap k A)).rdim x = 1 := by
  simp only [Sp.rdim_map]
  rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change _ ↔ (algebraMap k A).Smooth ∧ _
  rw [RingHom.smooth_algebraMap]
  constructor
  · intro h
    exact ⟨h.toSmooth, fun x => congrFun h.rankAtStalk x⟩
  · rintro ⟨hs,h⟩
    exact { rankAtStalk := funext h }

lemma smoothCurve_iff_aff [Algebra.FiniteType k A] :
    SmoothCurve k A ↔ Smooth (aff k A).π ∧ ∀ x, (aff k A).π.rdim x = 1 :=
  smoothCurve_iff_sp

lemma SmoothCurve.smooth_aff (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    [h : SmoothCurve k A] : Smooth (aff k A).π :=
  (smoothCurve_iff_aff.mp h).1

lemma SmoothCurve.rdim_aff [h : SmoothCurve k A] (x : (aff k A).X) :
    (aff k A).π.rdim x = 1 :=
  (smoothCurve_iff_aff.mp h).2 x

open CategoryTheory in
lemma exists_aff_curve (X : SchFT k) [IsAffine X.X] [Smooth X.π]
    (hd : ∀ x, X.π.rdim x = 1) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : SmoothCurve k A),
      Nonempty (X ≅ aff k A) := by
  obtain ⟨A, _, _, _, ⟨e⟩⟩ := X.exists_aff
  have : SmoothCurve k A := by
    rw [smoothCurve_iff_aff, ← e.inv.over]
    refine ⟨inferInstance, fun x => ?_⟩
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, hd, zero_add]
  exact ⟨A, _, _, this, ⟨e⟩⟩

end OAI.NumberTheory.Transcendence.Curves

end
end

-- OAI.NumberTheory.Transcendence.Geo.Affine.Low
section

/-! # Small supports for affine schemes

A set has the `Low` property through dimension `n` if every tuple of
more than `n` global functions satisfies an integral polynomial relation
on it. Applied to affine schemes over an algebraic number field, this
records a dimension bound on Zariski closures in a way that will interact
directly with global de Rham forms. The basic properties here work over ℤ.
-/

section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

/-- Any tuple of global functions of length greater than `n` satisfies
a nontrivial integral polynomial relation on `s`. -/
def Low (X : Scheme.{u}) (s : Set X) (n : ℤ) : Prop :=
  ∀ m : ℕ, n < m → ∀ x : Fin m → Γ(X, ⊤), ∃ P : MvPolynomial (Fin m) ℤ,
    P ≠ 0 ∧ ∀ y ∈ s, y ∉ X.basicOpen (MvPolynomial.aeval x P)

variable {X Y : Scheme.{u}} {s t : Set X} {n n' : ℤ}

lemma Low.empty : X.Low ∅ n :=
  fun _ _ _ => ⟨1, one_ne_zero, fun _ h => h.elim⟩

lemma Low.subset (h : X.Low s n) (ht : t ⊆ s) : X.Low t n := by
  intro m hm x
  obtain ⟨p, hp, H⟩ := h m hm x
  exact ⟨p, hp, fun y hy => H y (ht hy)⟩

lemma Low.mono (h : X.Low s n) (hn : n ≤ n') : X.Low s n' :=
  fun m hm => h m (hn.trans_lt hm)

lemma Low.union (hs : X.Low s n) (ht : X.Low t n) : X.Low (s ∪ t) n := by
  intro m hm x
  obtain ⟨p, hp, H⟩ := hs m hm x
  obtain ⟨q, hq, K⟩ := ht m hm x
  refine ⟨p*q, mul_ne_zero hp hq, ?_⟩
  rw [map_mul, basicOpen_mul]
  rintro y (hy|hy) ⟨h₁,h₂⟩
  · exact H y hy h₁
  · exact K y hy h₂

lemma Low.biUnion {ι : Type*} {I : Set ι} (hi : I.Finite) {s : ι → Set X}
    (hs : ∀ i ∈ I, X.Low (s i) n) : X.Low (⋃ i ∈ I, s i) n := by
  induction I, hi using Set.Finite.induction_on with
  | empty => simpa using (empty (X := X) (n := n))
  | @insert i I _ _ ih =>
    rw [Set.biUnion_insert]
    exact (hs i (Set.mem_insert ..)).union (ih fun j hj => hs j (Set.mem_insert_of_mem _ hj))

lemma Low.iUnion {ι : Type*} [Finite ι] {s : ι → Set X}
    (hs : ∀ i, X.Low (s i) n) : X.Low (⋃ i, s i) n := by
  simpa using biUnion (Set.toFinite Set.univ) (fun i _ => hs i)

lemma Low.closure (h : X.Low s n) : X.Low (closure s) n := by
  intro m hm x
  obtain ⟨p, hp, H⟩ := h m hm x
  exact ⟨p, hp, fun _ hy => closure_minimal (fun _ => H _) (X.basicOpen _).isOpen.isClosed_compl hy⟩

lemma Hom.preimage_basicOpen_aeval (f : X ⟶ Y) {ι : Type*}
    (x : ι → Γ(Y, ⊤)) (p : MvPolynomial ι ℤ) :
    f ⁻¹ᵁ Y.basicOpen (MvPolynomial.aeval x p) =
    X.basicOpen (MvPolynomial.aeval (f.appTop ∘ x) p) := by
  rw [preimage_basicOpen_top]
  exact congrArg X.basicOpen
    (MvPolynomial.comp_aeval_apply x (f.appTop.hom.toIntAlgHom) p)

lemma Low.image (h : X.Low s n) (f : X ⟶ Y) : Y.Low (f '' s) n := by
  intro m hm x
  obtain ⟨p, hp, H⟩ := h m hm (f.appTop ∘ x)
  rw [← f.preimage_basicOpen_aeval] at H
  refine ⟨p, hp, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact H y hy

lemma Low.relation (h : X.Low s n) [IsReduced Y] (f : Y ⟶ X)
    (hf : ∀ y, f y ∈ s) {m : ℕ} (hm : n < m) (x : Fin m → Γ(X, ⊤)) :
    ∃ p : MvPolynomial (Fin m) ℤ, p ≠ 0 ∧ MvPolynomial.aeval (f.appTop ∘ x) p = 0 := by
  obtain ⟨p, hp, H⟩ := h m hm x
  refine ⟨p, hp, eq_zero_of_basicOpen_eq_bot _ ?_⟩
  rw [← f.preimage_basicOpen_aeval]
  exact le_bot_iff.mp fun y hy => (H _ (hf y) hy).elim

end AlgebraicGeometry.Scheme

end
end

-- OAI.NumberTheory.Transcendence.Geo.Affine.LowDifferential
section

/-! # Small images give small differential rank

For a morphism with low-dimensional image from a smooth affine
over a field in characteristic zero, the pullback of a product
of global differentials vanishes in degrees higher than the
image dimension bound.

Uses an elementary Cramer-rule argument: on a reduced ring with
torsionfree additive group, an integral polynomial relation kills
any alternating differential in the corresponding variables.
-/

section

namespace OAI.NumberTheory.Transcendence.Affine

open MvPolynomial

variable {ι : Type*}

/-- The only predicates on integral polynomials closed under
coordinate derivatives and avoiding nonzero constants are supported
at zero. -/
private lemma stable (P : MvPolynomial ι ℤ → Prop)
    (hc : ∀ z, P (C z) → z = 0)
    (hd : ∀ p, P p → ∀ i, P (pderiv i p)) (p) (hp : P p) : p = 0 := by
  classical
  suffices ∀ n p, P p →
      (∀ m, n ≤ Finsupp.sum m (fun _ k => k) → coeff m p = 0) → p = 0 by
    apply this (totalDegree p + 1) p hp
    intro m hm
    by_contra h
    exact (Nat.not_succ_le_self _) (hm.trans (le_totalDegree (mem_support_iff.mpr h)))
  intro n
  induction n with
  | zero =>
    intro p hp H
    ext m
    simpa using H m (Nat.zero_le _)
  | succ n ih =>
    intro p hp H
    have derivCoeff (i : ι) (m : ι →₀ ℕ) :
        coeff m (pderiv i p) = coeff (m + Finsupp.single i 1) p * (m i + 1) :=
      coeff_pderiv p m
    have dp (i : ι) : pderiv i p = 0 := by
      apply ih _ (hd p hp i)
      intro m hm
      rw [derivCoeff, H, zero_mul]
      simpa [Finsupp.sum_add_index'] using Nat.add_le_add_right hm 1
    let z := coeff 0 p
    have e : p = C z := by
      ext m
      by_cases hm : m = 0
      · rw [hm, coeff_C, ite_eq_left rfl]
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra! h
        exact hm (Finsupp.ext h)
      rw [coeff_C, ite_eq_right (Ne.symm hm)]
      have he := congrArg (coeff (m - Finsupp.single i 1)) (dp i)
      rw [derivCoeff, Finsupp.sub_add_single_one_cancel hi, coeff_zero_apply] at he
      exact (mul_eq_zero.mp he).resolve_right (by omega)
    rw [e] at hp
    rw [e, hc _ hp, map_zero]

variable {A : Type*} [CommRing A]

private lemma deriv_aeval (x : ι → A)
    (D : A →+ A) (deriv : ∀ a b, D (a*b) = a * D b + b * D a)
    (i : ι) (h : ∀ j ≠ i, D (x j) = 0) (p : MvPolynomial ι ℤ) :
    D (aeval x p) = D (x i) * aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    have h₁ : D 1 = 0 := by simpa using deriv 1 1
    have hz : D ↑z = 0 := by rw [← zsmul_one, map_zsmul, h₁, smul_zero]
    rw [pderiv_C, map_zero, mul_zero]
    simpa using hz
  | add _ _ hp hq => rw [map_add, map_add, map_add, map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    rw [map_mul, deriv, hp, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
    obtain rfl | hj := eq_or_ne j i
    · rw [pderiv_X_self, map_one]
      ring
    · rw [h j hj, pderiv_X_of_ne hj, map_zero]
      ring

variable [IsReduced A]

private lemma deriv_ann (D : A →+ A) (deriv : ∀ a b, D (a*b) = a * D b + b * D a)
    {a b : A} (h : a*b = 0) : D a * b = 0 := by
  have hd := deriv a b
  rw [h, map_zero] at hd
  apply IsNilpotent.eq_zero
  use 2
  linear_combination -(D a * b) * hd - (D a * D b) * h

variable {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- Polynomial dependence forces vanishing of alternating differentials. -/
lemma alternating_deriv_eq_zero [Module.Projective A N]
    (char : ∀ (z : ℤ) (a : A), (z : A) * a = 0 → a ≠ 0 → z = 0)
    (d : A →+ M) (deriv : ∀ a b, d (a*b) = a • d b + b • d a)
    (ω : M [⋀^ι]→ₗ[A] N) (x : ι → A)
    {p : MvPolynomial ι ℤ} (hp : p ≠ 0) (h : aeval x p = 0) :
    ω (d ∘ x) = 0 := by
  classical
  apply Module.eval_apply_injective A
  apply LinearMap.ext
  intro φ
  let w := φ (ω (d ∘ x))
  change w = φ 0
  rw [map_zero]
  by_contra hw
  apply hp
  refine stable (fun p => aeval x p * w = 0) ?_ ?_ p (by rw [h, zero_mul])
  · intro z hz
    exact char z w (by simpa using hz) hw
  intro q hq i
  let f := φ.comp (ω.toMultilinearMap.toLinearMap (d ∘ x) i)
  let D := f.toAddMonoidHom.comp d
  have hD (a b : A) : D (a*b) = a * D b + b * D a := by
    change f (d _) = _
    rw [deriv, map_add, map_smul, map_smul]
    rfl
  have hii : D (x i) = w := by
    change φ (ω (Function.update (d ∘ x) i ((d ∘ x) i))) = _
    rw [Function.update_eq_self]
  have hji (j : ι) (ne : j ≠ i) : D (x j) = 0 := by
    change φ (ω (Function.update (d ∘ x) i ((d ∘ x) j))) = _
    rw [ω.map_eq_zero_of_eq _ (by simp [ne]) ne, map_zero]
  have e := deriv_ann D hD hq
  rw [deriv_aeval x D hD i hji, hii] at e
  apply IsNilpotent.eq_zero
  exact ⟨2, by linear_combination aeval x (pderiv i q) * e⟩

end OAI.NumberTheory.Transcendence.Affine

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u
variable {k : Type*} [Field k] [CharZero k]
variable {X Y : Scheme.{u}} {s : Set X} {n : ℤ}

lemma Low.alternating_deriv_eq_zero
    {M N : Type*} [AddCommGroup M] [Module Γ(Y, ⊤) M]
    [AddCommGroup N] [Module Γ(Y, ⊤) N] [Module.Projective Γ(Y, ⊤) N]
    (h : X.Low s n) [IsReduced Y] (char : k →+* Γ(Y, ⊤))
    (f : Y ⟶ X) (hf : ∀ y, f y ∈ s)
    (d : Γ(Y, ⊤) →+ M) (deriv : ∀ a b, d (a*b) = a • d b + b • d a)
    {m : ℕ} (hm : n < m) (ω : M [⋀^Fin m]→ₗ[Γ(Y, ⊤)] N)
    (x : Fin m → Γ(X, ⊤)) :
    ω (fun i => d (f.appTop (x i))) = 0 := by
  obtain ⟨p, hp, hzero⟩ := h.relation f hf hm x
  refine OAI.NumberTheory.Transcendence.Affine.alternating_deriv_eq_zero ?_ d deriv ω _ hp hzero
  intro z a e ha
  by_contra hz
  have hu := (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero (α := k) |>.mpr hz)).map char
  rw [map_intCast] at hu
  exact ha (hu.mul_right_eq_zero.mp e)

end AlgebraicGeometry.Scheme

end
end

-- OAI.NumberTheory.Transcendence.Geo.Affine.LowStalk
section

/-! # Relative differential pullback vanishes along thin maps
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Low

lemma relation_mapOs {X Y : Scheme.{u}} {f : X ⟶ Y} [IsReduced X] {n : ℤ}
    (h : Y.Low (Set.range f) n) {m : ℕ} (hm : n < m)
    (x : X) (a : Fin m → Γ(Y, ⊤)) :
    ∃ p : MvPolynomial (Fin m) ℤ, p ≠ 0 ∧
      MvPolynomial.aeval (fun i => f.mapOs x (Y.germOs ⊤ _ trivial (a i))) p = 0 := by
  obtain ⟨p,hp,e⟩ := h.relation f (Set.mem_range_self) hm a
  refine ⟨p,hp,?_⟩
  have e' (i : Fin m) : f.mapOs x (Y.germOs ⊤ (f x) trivial (a i)) =
      X.germOs ⊤ x trivial (f.appTop (a i)) :=
    (f.mapOs_germOs ⊤ x (show f x ∈ (⊤ : Y.Opens) from trivial) (a i)).trans rfl
  simp_rw [e']
  let g := (X.germOs ⊤ x trivial).toIntAlgHom
  refine (MvPolynomial.comp_aeval_apply (f.appTop ∘ a) g p).symm.trans ?_
  rw [e, map_zero]

end AlgebraicGeometry.Scheme.Low

namespace OAI.NumberTheory.Transcendence.LogFam.Map

variable {S T : LogSch} {A : LogFam S} {B : LogFam T} {f : S ⟶ T} {n : ℤ}

lemma pieceMap_eq_zero (g : A.Map B f) (x : A.X)
    [IsAffine B.X] [IsReduced A.X]
    {k : Type*} [Field k] [CharZero k] (char : k →+* A.X.Os x)
    (s : A.π.IsStrict) (t : B.π.IsStrict) (h : A.π.hom.SmoothAt x)
    (low : B.X.Low (Set.range g.hom.hom) n)
    {m : ℤ} (hm : n < m) :
    (g.allows x).pieceMap m = 0 := by
  obtain neg|pos := lt_or_ge m 0
  · have := (A.diff.stalk x).piece_subsingleton_neg neg
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  lift m to ℕ using pos
  let y := g.hom.hom x
  apply LinearMap.ext_on ((B.diff.stalk y).wedge_span
    (B.span_dx_of_strict (t y) (isAffineOpen_top _) trivial))
  rintro _ ⟨v,hv,rfl⟩
  rw [LinearMap.zero_apply, Diff.Allows.pieceMap_wedge]
  choose a ha using fun i => hv (Set.mem_range_self i)
  have e : (g.allows x).omegaMap ∘ v =
      (A.diff.stalk x).dx ∘
        (fun i => g.hom.hom.mapOs x (B.X.germOs ⊤ _ trivial (a i))) := by
    funext i
    erw [Function.comp_apply, ← ha i, Function.comp_apply,
      Diff.Allows.omegaMap_dx]
    rfl
  rw [e]
  obtain ⟨p,hp,hzero⟩ := low.relation_mapOs hm x a
  obtain ⟨b⟩ := A.exists_strict_basis (s x) h
  have := (A.diff.stalk x).piece_free b m
  have : IsReduced (A.total.X.𝒪.stalk x) :=
    inferInstanceAs (IsReduced (A.X.presheaf.stalk x))
  refine Affine.alternating_deriv_eq_zero ?_ _ (A.diff.stalk x).dx_mul _ _ hp hzero
  intro z a e ha
  by_contra hz
  have hu := (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero (α := k) |>.mpr hz)).map char
  rw [map_intCast] at hu
  exact ha (hu.mul_right_eq_zero.mp e)

end OAI.NumberTheory.Transcendence.LogFam.Map

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
section

/-! # Global forms vanish along thin maps and in high degrees
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace DiffSpace

variable {A B : DiffSpace} {i : ℤ}

private def valAt (A : DiffSpace) (p : A.site.pt) (i : ℤ) :
    (sections.obj A).E i →+ (A.diff.stalk p).cdga.Piece i :=
  ((deRham.data.obj A).sectionEval (Sh.const _ Unit) p ()).f i

private lemma valAt_ext {x y : (sections.obj A).E i}
    (h : ∀ p, valAt A p i x = valAt A p i y) : x = y :=
  CxSh.section_ext (A := deRham.data.obj A) (U := Sh.const _ Unit)
    (fun p _ => h p)

lemma sections_subsingleton
    (h : ∀ p, Subsingleton ((A.diff.stalk p).cdga.Piece i)) :
    Subsingleton ((sections.obj A).E i) :=
  ⟨fun _ _ => valAt_ext fun _ => Subsingleton.elim _ _⟩

lemma sections_zero (f : A ⟶ B)
    (h : ∀ p, (f.allows p).pieceMap i = 0) :
    (sections.map f).f i = 0 := by
  apply AddMonoidHom.ext
  intro x
  change _ = 0
  refine valAt_ext fun p => ?_
  rw [map_zero]
  change (f.allows p).pieceMap i (valAt B _ i x) = 0
  rw [h, LinearMap.zero_apply]

end DiffSpace

namespace Geo

open Opposite

lemma NΓ_subsingleton_high {K : Type} [CommRing K] (X : SchFT K) [Smooth X.π] {i : ℤ}
    (h : ∀ x, X.π.rdim x < i) :
    Subsingleton (((NΓ K).obj (op X)).E i) := by
  apply DiffSpace.sections_subsingleton (A := (naiveSpaces K).obj X)
  intro p
  exact ((LogFam.ofSFT _).obj X).piece_subsingleton_of_strict
    (LogSch.unitsMap_strict X.π p) (X.π.smoothAt p) (h p)

lemma NΓ_low {K : Type} [Field K] [CharZero K] {X Y : SchFT K}
    [Smooth X.π] [IsAffine Y.X] (f : X ⟶ Y)
    {n i : ℤ} (low : Y.X.Low (Set.range f.hom) n) (hi : n < i) :
    ((NΓ K).map f.op).f i = 0 := by
  apply DiffSpace.sections_zero ((naiveSpaces K).map f)
  intro p
  let : IsReduced ((LogFam.ofSFT (Sp K)).obj X).X :=
    show IsReduced X.X from Smooth.isReduced X.π
  let : IsAffine ((LogFam.ofSFT (Sp K)).obj Y).X :=
    show IsAffine Y.X from inferInstance
  let char := X.π.spStalk (show X.X from p)
  exact LogFam.Map.pieceMap_eq_zero ((LogFam.ofSFT _).map f)
    p char (LogSch.unitsMap_strict X.π) (LogSch.unitsMap_strict Y.π)
    (X.π.smoothAt p) low hi

end Geo

namespace Cell
open Geo ZArrow

variable {K : Type} [Field K] [CharZero K]

lemma act_NΓ_low {X Y B : SchFT K} [Smooth X.π] [IsAffine Y.X]
    (u : (FreeAbelianGroup (X ⟶ B))) (v : B ⟶ Y)
    {n i : ℤ} (low : Y.X.Low (Set.range v.hom) n) (hi : n < i) :
    (act (NΓ K) (ZArrow.comp u (FreeAbelianGroup.of v))).f i = 0 := by
  induction u using FreeAbelianGroup.induction_on with
  | zero => simp
  | of u =>
    rw [ZArrow.of_comp_of, act_of]
    exact NΓ_low _ (low.subset (Set.range_comp_subset_range u.hom v.hom)) hi
  | neg _ h => rw [ZArrow.neg_comp, map_neg, Cx.neg_f, h, neg_zero]
  | add _ _ h k => rw [ZArrow.add_comp, map_add, Cx.add_f, h, k, add_zero]

lemma pull_NΓ_low {D A : Cell (SchFT K)} (f : D ⟶ A) (n : ℤ)
    (sm : ∀ i, Smooth (D.X i).π) (aff : ∀ j, IsAffine (A.X j).X)
    (low : ∀ i j, ∃ (B : SchFT K) (u : (FreeAbelianGroup (D.X i ⟶ B))) (v : B ⟶ A.X j),
      f.f i j = ZArrow.comp u (FreeAbelianGroup.of v) ∧
      (A.X j).X.Low (Set.range v.hom) (n - A.deg j - 1)) :
    (pull (NΓ K) f).f n = 0 := by
  apply AddMonoidHom.ext; intro x; apply Cochain.ext; intro i q
  simp only [val_pull, AddMonoidHom.zero_apply, val_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : A.deg j + q = n
  · obtain ⟨B,u,v,e,l⟩ := low i j
    rw [e, act_NΓ_low (i := q) u v l (by omega), AddMonoidHom.zero_apply]
  rw [x.supp j q h, map_zero]

end Cell
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Scheme.HdR
section

/-!
# Degree-one de Rham bridge

Reconciles the concrete affine `Curves.HdR` with the hypercohomology model
`Geo.N`. A degree-one differential calculation with the existing derived
comparison on affine schemes; also records that every regular differential
gives a cycle.

We use the ordinary ring-to-sections map (`spCoord`, over the identity
square of aff(k,A) → Sp k); thus these are literally the classes of forms.
See `HdR.exists_equiv`. Also records field descent for a path-frame form basis.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry SFT Opposite KaehlerDifferential

namespace OAI.NumberTheory.Transcendence.Curves.HdR

open Geo LogFam

variable (k A : Type) [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]

def readOmega : Ω[A⁄k] ≃ₗ[A] ((rd (algebraMap k A))).Omega :=
  Diff.ordEquiv (Prelog.trivHom (Prelog.triv A) (algebraMap k A))

omit [SmoothCurve k A] in
lemma readOmega_D (a : A) : readOmega k A (D k A a) = ((rd (algebraMap k A))).dx a :=
  Diff.ordEquiv_D (Prelog.trivHom (Prelog.triv A) (algebraMap k A)) a

def coord : ((Functor.obj (ofSFT _) (aff k A))).RingCoord ⊤ (algebraMap k A) :=
  ((Functor.obj (ofSFT _) (aff k A))).spCoord _ (𝟙 (Sp k)) (𝟙 (Sp A))
    ((Category.comp_id ((aff k A)).π).trans (Category.id_comp _).symm)

def sectionMap : ((rd (algebraMap k A))).cdga.cx.Hom (Functor.obj (NΓ k) (op (aff k A))) := (coord k A).toSec

lemma sectionMap_bij (i : ℤ) : Function.Bijective ((sectionMap k A).f i) :=
  let : IsIso (𝟙 (Sp k)) := IsIso.id _
  let : IsIso (𝟙 (Sp A)) := IsIso.id _
  (@affineModel_spCoord _ _ _ _ _ (Functor.obj (ofSFT _) (aff k A)) (algebraMap k A) (𝟙 (Sp k)) (𝟙 (Sp A))
    ((Category.comp_id ((aff k A)).π).trans (Category.id_comp _).symm)
    (IsIso.id _) (IsIso.id _) (LogSch.unitsMap_strict ((aff k A)).π)).toSec_bij i

lemma sectionMap_smul (i : ℤ) (r : k) (x : ((rd (algebraMap k A))).cdga.Piece i) :
    (sectionMap k A).f i (algebraMap k A r • x) = r • (sectionMap k A).f i x :=
  spCoord_toSec_smul (X := (Functor.obj (ofSFT _) (aff k A))) (algebraMap k A) (𝟙 (Sp k)) _ _ _ _ _

/-- The regular differential as global differential form. -/
def form : Ω[A⁄k] →ₗ[k] ((Functor.obj (NΓ k) (op (aff k A)))).E 1 where
  toFun w := (sectionMap k A).f 1 (((rd (algebraMap k A))).gen (readOmega k A w))
  map_add' := by intros; erw [map_add, map_add, map_add]
  map_smul' r w := by
    rw [← IsScalarTower.algebraMap_smul A, map_smul, map_smul, sectionMap_smul]
    rfl

lemma form_bij : Function.Bijective (form k A) :=
  (sectionMap_bij k A 1).comp (((rd (algebraMap k A))).gen.bijective.comp (readOmega k A).bijective)

def fn (a : A) : ((Functor.obj (NΓ k) (op (aff k A)))).E 0 := (sectionMap k A).f 0 (((rd (algebraMap k A))).base a)

lemma fn_bij : Function.Bijective (fn k A) :=
  (sectionMap_bij k A 0).comp ((rd (algebraMap k A))).base.bijective

lemma form_D (a : A) :
    form k A (D k A a) = ((Functor.obj (NΓ k) (op (aff k A)))).d (i := 0) (j := 1) (by decide) (fn k A a) := by
  unfold fn
  erw [Cx.Hom.comm]
  change (sectionMap k A).f 1 (((rd (algebraMap k A))).gen (readOmega k A _)) =
    (sectionMap k A).f 1 (((rd (algebraMap k A))).cdga.diff (show 0 + 1 = (1 : ℤ) from rfl) _)
  rw [readOmega_D, Diff.diff_base, Diff.gen_dx]

lemma cycle (b : ((Functor.obj (NΓ k) (op (aff k A)))).E 1) : ((Functor.obj (NΓ k) (op (aff k A)))).Cycle b := by
  have := SmoothCurve.smooth_aff k A
  have := NΓ_subsingleton_high (aff k A) (i := 1 + 1)
    (fun x => by rw [SmoothCurve.rdim_aff]; decide)
  exact Subsingleton.elim _ _

def secClass : Ω[A⁄k] →ₗ[k] ((Functor.obj (NΓ k) (op (aff k A)))).H 1 where
  toFun w := ((Functor.obj (NΓ k) (op (aff k A)))).cl (form k A w)
  map_add' _ _ := by rw [map_add]; exact Cx.cl_add (cycle ..) (cycle ..)
  map_smul' _ _ := by rw [map_smul]; exact Cx.cl_smul _ (cycle ..)

lemma secClass_surj : Function.Surjective (secClass k A) := by
  intro x
  obtain ⟨y, -, rfl⟩ := Cx.cl_surj x
  obtain ⟨w, rfl⟩ := (form_bij k A).surjective y
  exact ⟨w, rfl⟩

lemma secClass_ker :
    LinearMap.range (D k A).toLinearMap = LinearMap.ker (secClass k A) := by
  ext w
  change (∃ a, D k A a = w) ↔ ((Functor.obj (NΓ k) (op (aff k A)))).cl (form k A w) = 0
  rw [Cx.cl_eq_zero (cycle ..), Cx.bdry_iff (i := 0) (j := 1) (by decide),
    (fn_bij k A).surjective.exists]
  simp_rw [← form_D, (form_bij k A).injective.eq_iff]

/-- Bridge the concrete curve quotient to the degree-one cohomology
of the derived algebraic de Rham sections. -/
theorem exists_equiv :
    ∃ e : HdR k A ≃ₗ[k] ((N k).obj (op (aff k A))).H 1,
      ∀ w : Ω[A⁄k], e (classOf k A w) =
        ((N k).obj (op (aff k A))).cl (((Ninto k).app (op (aff k A))).f 1 (form k A w)) := by
  let L : ((Functor.obj (NΓ k) (op (aff k A)))).H 1 →ₗ[k] ((N k).obj (op (aff k A))).H 1 :=
    { ((Ninto k).app (op (aff k A))).H 1 with map_smul' := (Ninto_linear (op (aff k A))).H_smul }
  refine ⟨(Submodule.quotEquivOfEq _ _ (secClass_ker k A)).trans
    (((secClass k A).quotKerEquivOfSurjective (secClass_surj k A)).trans
      (.ofBijective L (Ninto_qiso_affine (aff k A) 1))), fun w => ?_⟩
  exact ((Ninto k).app (op (aff k A))).H_cl (cycle k A (form k A w))

end OAI.NumberTheory.Transcendence.Curves.HdR

namespace OAI.NumberTheory.Transcendence.Curves.IsFormBasis

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {α : Type*}

theorem baseChange_iff (ω : α → Ω[A⁄k])
    {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    (f : A →ₐ[k] B) (hf : IsBaseChange K (HdR.mapTo K f)) :
    IsFormBasis (fun i => omegaMapTo K f (ω i)) ↔ IsFormBasis ω := by
  refine ⟨fun h => ⟨LinearIndependent.of_comp (HdR.mapTo K f) ?_, ?_⟩,
    fun h => h.baseChange f hf⟩
  · apply LinearIndependent.restrict_scalars (K := K)
    · simpa only [Algebra.smul_def, mul_one] using (algebraMap k K).injective
    · simpa only [Function.comp_def, HdR.mapTo_classOf] using h.independent
  · apply Submodule.baseChange_injective (A := K)
    rw [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp,
      ← (h.basis.map hf.equiv.symm).span_eq]
    refine congrArg (fun g => Submodule.span K (Set.range g)) (funext fun i => ?_)
    rw [Module.Basis.map_apply, h.basis_apply, ← HdR.mapTo_classOf, hf.equiv_symm_apply]
    rfl

theorem tensor_iff (K : Type) [Field K] [Algebra k K] (ω : α → Ω[A⁄k]) :
    IsFormBasis (fun i =>
      omegaMapTo K (Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k K A) (ω i)) ↔
      IsFormBasis ω :=
  baseChange_iff ω _ (HdR.isBaseChange_tensor ..)

end OAI.NumberTheory.Transcendence.Curves.IsFormBasis

end
end
end
