import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Unramified.Field
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part040Analytic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.FieldDerivation
section

/-!
# Derivations of field extensions in characteristic zero

Shared utility (exponential papers: the right-equivariant tangent
argument). The main result `derivation_of_independent` solves arbitrarily
prescribed increments on an algebraically independent family. Conversely,
elements algebraic over that family have their increments uniquely
determined.

This file includes, with modifications (module/dependency changes, universe
generality, namespace, additional results), sections lines 452–489 and
547–643 of

OAI/LinearAlgebra/MatrixExponent/Rectangle/Verification/Geometry/Jacobian.lean
(openai/math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68);
Apache 2.0, see LICENSE.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation

section
/-!
# Derivations as maps to dual numbers

The first coordinate records the field embedding and the second records the derivation.
-/

variable {F K E : Type*} [Field F] [Field K] [Field E]

def prolong [Algebra F K] [Algebra K E] (D : Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x, algebraMap K E (D x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]

def extract [Algebra F E] (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : F, (f (algebraMap F E a)).snd = 0) : Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]

end

/-!
# Lifting values on independent elements to dual numbers

A field of characteristic zero is formally smooth over any subfield.
It is also formally smooth over the polynomial subalgebra generated
by independent elements, since passing to its fraction field is a
localization. Consequently we can specify first-order increments
on the generators and on the coefficient field simultaneously.
-/

private theorem smooth (K E : Type*) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

private theorem section_of_smooth {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))

/-! # Independent coordinates and derivations of field extensions -/

section

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]

/-- Prescribe increments over an arbitrary derivation on the coefficient field. -/
theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩

/-- The infinitesimal increments of an independent family may be prescribed arbitrarily. -/
theorem derivation_of_independent {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩

/-! ## Uniqueness and converses -/

variable {y : E}

theorem deriv_zero_of_isAlgebraic (D : Derivation K E E) (h : IsAlgebraic K y) :
    D y = 0 := by
  have : CharZero K := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))

theorem isAlgebraic_iff_deriv_zero : IsAlgebraic K y ↔ ∀ D : Derivation K E E, D y = 0 := by
  refine ⟨fun h D => deriv_zero_of_isAlgebraic D h, fun h => ?_⟩
  by_contra hy
  have hyt : AlgebraicIndependent K (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D, hD⟩ := derivation_of_independent hyt (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))

open IntermediateField

variable {s : Set E} {D D' : Derivation K E E}

omit [CharZero E] in
private theorem deriv_zero_adjoin (h : ∀ x ∈ s, D x = 0) (hy : y ∈ adjoin K s) :
    D y = 0 := by
  induction hy using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]

theorem deriv_zero_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = 0) : D y = 0 := by
  let d : Derivation (adjoin K s) E E := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a x
      change D (a.val * x) = a.val * D x
      rw [D.leibniz, deriv_zero_adjoin h a.property, smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  exact deriv_zero_of_isAlgebraic d hy

theorem deriv_eq_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = D' x) : D y = D' y := by
  rw [← sub_eq_zero, ← Derivation.sub_apply]
  exact deriv_zero_of_isAlgebraic_adjoin hy fun x hx =>
    by rw [Derivation.sub_apply, sub_eq_zero, h x hx]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem algebraicIndependent_iff_deriv {ι : Type*} {x : ι → E} :
    AlgebraicIndependent K x ↔
      ∀ v : ι → E, ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  refine ⟨derivation_of_independent, fun h => ?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D, hD⟩ := h fun j => if j ∈ t then 0 else 1
  have hne : D (x i) ≠ 0 := by rw [hD, ite_eq_right hi]; exact one_ne_zero
  let s := x '' t
  have his : IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j, hj, rfl⟩
  rw [hD, ite_eq_left hj]

/-- Intertwining derivations extends from generators to all elements
algebraic over those generators. -/
theorem deriv_intertwine_of_isAlgebraic_adjoin
    {L : Type*} [Field L] [Algebra K L] {D₂ : Derivation K L L}
    (e : E ≃ₐ[K] L)
    (hy : IsAlgebraic (adjoin K s) y)
    (h : ∀ x ∈ s, e (D x) = D₂ (e x)) : e (D y) = D₂ (e y) := by
  let d : Derivation K E E := {
    toFun x := e.symm (D₂ (e x))
    map_add' := by intros; simp
    map_smul' := by intros; simp
    map_one_eq_zero' := by change e.symm (D₂ (e 1)) = 0; simp
    leibniz' := by
      intro a b
      change e.symm (D₂ (e _)) = a * e.symm (D₂ (e b)) + b * e.symm (D₂ (e a))
      simp [D₂.leibniz, smul_eq_mul] }
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact deriv_eq_of_isAlgebraic_adjoin (D' := d) hy fun x hx =>
    show D x = e.symm (D₂ (e x)) by rw [← h x hx, e.symm_apply_apply]

end

end OAI.NumberTheory.Transcendence.FieldDerivation

end
end

-- OAI.NumberTheory.Transcendence.Curves.Shrink
section

noncomputable section

/-!
# Finite projection

We prove the shrinking specifications for smooth affine curves in characteristic zero:

1. Start with any finite projection (Noether normalization) and replace it by a high
power plus a low-order correction so as to kill the given closed points. Call this t.
2. Use CRT to find a function g vanishing simply at all zeros of t.
3. The function t^N + c g is again finite if N sufficiently large.
4. Choose c so all zeros are simple, by generic smoothness. The argument uses a
product of residue fields to capture putative bad zeros at every c simultaneously.
Differentiating the pencil in that product yields dc = 0 away from base locus, so
the tuple c would be algebraic, impossible.
5. Use Jacobi–Zariski for étaleness, then shrink target.
-/

open KaehlerDifferential TensorProduct Polynomial

namespace OAI.NumberTheory.Transcendence.Curves
namespace ProjectionProof

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

section

variable {R : Type} [CommRing R]

lemma exists_residue_injective [IsDomain R] [Algebra k R] (f : R →ₐ[k] A)
    (hf : Function.Injective f) :
    ∃ (p : Ideal A) (_ : p.IsPrime),
      Function.Injective ((IsScalarTower.toAlgHom k A p.ResidueField).comp f) := by
  obtain ⟨p, -, hp, h⟩ := Ideal.exists_ideal_comap_le_prime (f := f) ⊥ ⊥
    ((RingHom.injective_iff_ker_eq_bot f).mp hf).le
  refine ⟨p, hp, (RingHom.injective_iff_ker_eq_bot _).mpr
    (le_bot_iff.mp fun x hx => h (show f x ∈ p from Ideal.algebraMap_residueField_eq_zero.mp hx))⟩

lemma algebraic_of_D_zero [CharZero k] {x : A} (h : D k A x = 0) :
    IsAlgebraic k x := by
  by_contra hx
  obtain ⟨p, hp, hi⟩ := exists_residue_injective (aeval (R := k) x)
    (transcendental_iff_injective.mp hx)
  let K := p.ResidueField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let y := (IsScalarTower.toAlgHom k A K) x
  have hd : D k K y = 0 := by
    rw [show y = algebraMap A K x from rfl, ← map_D k k, h, map_zero]
  have ht : Transcendental k y := by
    rwa [transcendental_iff_injective, aeval_algHom]
  refine ht (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun d => ?_)
  simpa using congrArg d.liftKaehlerDifferential hd

end

variable (k A) in
lemma rank_one [SmoothCurve k A] (R : Type) [CommRing R] [Nontrivial R]
    [Algebra A R] [Module.Free R (R ⊗[A] Ω[A⁄k])] :
    Module.finrank R (R ⊗[A] Ω[A⁄k]) = 1 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  simpa [Module.rankAtStalk_eq_finrank_of_free, SmoothCurve.rankAtStalk]
    using Module.rankAtStalk_baseChange (R := A) (M := Ω[A⁄k]) p

section

variable [SmoothCurve k A] [CharZero k]

lemma dim_bound {n : ℕ} (f : MvPolynomial (Fin n) k →ₐ[k] A)
    (hf : Function.Injective f) : n ≤ 1 := by
  obtain ⟨p, hp, h⟩ := exists_residue_injective f hf
  let K := p.ResidueField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let x i := f (MvPolynomial.X i)
  have hi : AlgebraicIndependent k (fun i => algebraMap A K (x i)) := by
    have e : MvPolynomial.aeval (fun i => algebraMap A K (x i)) =
        (IsScalarTower.toAlgHom k A K).comp f := by ext i; rw [MvPolynomial.aeval_X]; rfl
    rwa [AlgebraicIndependent, e]
  have hi' : LinearIndependent K (fun i => (1:K) ⊗ₜ[A] D k A (x i)) := by
    apply LinearIndependent.of_comp (mapBaseChange k A K)
    refine linearIndependent_iff'.mpr fun s g eq i his => ?_
    obtain ⟨d, hd⟩ := FieldDerivation.derivation_of_independent hi
      (fun j => if j = i then 1 else 0)
    simpa [hd, mapBaseChange_tmul, his] using congrArg d.liftKaehlerDifferential eq
  simpa [rank_one k A K] using hi'.fintype_card_le_finrank

variable (k A) in
lemma normalization : ∃ t : A, (aeval (R := k) t).Finite := by
  cases subsingleton_or_nontrivial A
  · exact ⟨0, .of_surjective _ fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  obtain ⟨n, f, hf, h⟩ := exists_finite_inj_algHom_of_fg k A
  have hn := dim_bound f hf
  obtain ⟨g, hg⟩ : ∃ g : k[X] →ₐ[k] MvPolynomial (Fin n) k, Function.Surjective g := by
    clear f hf h
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
    · refine ⟨aeval 0, fun p => ⟨C (p.coeff 0), ?_⟩⟩
      rw [aeval_C]
      exact (MvPolynomial.eq_C_of_isEmpty p).symm
    · exact ⟨(MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toAlgHom,
        (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.surjective⟩
  refine ⟨f.comp g X, ?_⟩
  rw [aeval_algHom, aeval_X_left, AlgHom.comp_id]
  exact h.comp (.of_surjective _ hg)

end

section

open Submodule Set

lemma generators {t : A} (ht : (aeval (R := k) t).Finite) :
    ∃ B : Finset A, ∀ M : Submodule k A, (B : Set A) ⊆ M →
      (∀ x ∈ M, t * x ∈ M) → M = ⊤ := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : Module.Finite k[X] A := ht
  obtain ⟨B, hB⟩ := (Module.Finite.fg_top (R := k[X]) (M := A))
  refine ⟨B, fun M h hm => eq_top_iff.mpr fun x h0 => ?_⟩
  clear h0
  have hx : x ∈ span k[X] (B : Set A) := hB.symm ▸ mem_top
  induction hx using span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem M
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul p x _ hx =>
    rw [Algebra.smul_def]
    change aeval t p * x ∈ M
    induction p using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => rw [map_add, add_mul]; exact add_mem h₁ h₂
    | monomial n a =>
      rw [aeval_monomial, mul_assoc, ← Algebra.smul_def]
      apply M.smul_mem
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ', mul_assoc]; exact hm _ ih

lemma power_finite {t : A} (ht : (aeval (R := k) t).Finite)
    {W : Submodule k A} (hW : W.FG) :
    ∃ N > 1, ∀ a ∈ W, (aeval (R := k) (t ^ N + a)).Finite := by
  obtain ⟨B, hB⟩ := generators ht
  let r (n : ℕ) := (fun p : ℕ × A => t ^ p.1 * p.2) '' (Iio n ×ˢ (B : Set A))
  let F n := span k (r n)
  have mem {i n : ℕ} {b} (hi : i < n) (hb : b ∈ B) : t ^ i * b ∈ r n :=
    ⟨(i, b), ⟨hi, hb⟩, rfl⟩
  have sub {n} (hn : 0 < n) : (B : Set A) ⊆ r n :=
    fun _ hb => by simpa using mem hn hb
  have mo : Monotone F := fun _ _ h => span_mono (image_mono
    (prod_mono (Iio_subset_Iio h) Subset.rfl))
  have top : ⨆ n, F n = ⊤ := by
    apply hB
    · exact fun _ hb => (le_iSup F 1) (subset_span (sub zero_lt_one hb))
    · change (⨆ n, F n) ≤ comap (LinearMap.mul k A t) (⨆ n, F n)
      refine iSup_le fun n => span_le.mpr ?_
      rintro _ ⟨⟨i, b⟩, ⟨-, hb⟩, rfl⟩
      change t * (t ^ i * b) ∈ (⨆ n, F n)
      rw [← mul_assoc, ← pow_succ']
      exact (le_iSup F _) (subset_span (mem (lt_add_one _) hb))
  have compact := hW.mul (fg_span B.finite_toSet)
  rw [fg_iff_compact, isCompactElement_iff_le_of_directed_sSup_le] at compact
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := compact (range F) (range_nonempty _)
    mo.directed_le.directedOn_range (show _ ≤ ⨆ n, F n by rw [top]; exact le_top)
  let N := n+2
  have hN : 1 < N := by omega
  refine ⟨N, hN, fun a ha => ?_⟩
  let z := t ^ N + a
  let := (aeval (R := k) z).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun x => ((aeval z).commutes x).symm
  let M := span k[X] (r N)
  have Bsub : (B : Set A) ⊆ M := (sub (by omega)).trans subset_span
  have Fsub : F n ≤ M.restrictScalars k :=
    (mo (show n ≤ N by omega)).trans (span_le.mpr subset_span)
  have stable : M ≤ comap (LinearMap.mul k[X] A t) M := by
    apply span_le.mpr
    rintro _ ⟨⟨i, b⟩, ⟨(hi : i < N), hb⟩, rfl⟩
    change t * (t ^ i * b) ∈ M
    rw [← mul_assoc, ← pow_succ']
    rcases lt_or_eq_of_le (show i+1 ≤ N by omega) with h|h
    · exact subset_span (mem h hb)
    rw [h, show t ^ N = z - a from (add_sub_cancel_right _ _).symm, sub_mul]
    refine sub_mem ?_ (Fsub (hn (mul_mem_mul ha (subset_span hb))))
    rw [← aeval_X (R := k) z]
    change algebraMap k[X] A X * b ∈ M
    rw [← Algebra.smul_def]
    exact M.smul_mem X (Bsub hb)
  have hm : M = ⊤ := by
    apply restrictScalars_injective k
    exact hB (M.restrictScalars k) Bsub fun _ hx => stable hx
  change Module.Finite k[X] A
  constructor
  rw [← hm]
  exact fg_span (((finite_Iio N).prod B.finite_toSet).image _)

variable (k) [SmoothCurve k A]

local instance qFieldHere : OAI.projectionType (@Ideal.Quotient.field) := @Ideal.Quotient.field

lemma finite_quotient (m : Ideal A) [m.IsMaximal] : Module.Finite k (A ⧸ m) :=
  finite_of_finite_type_of_isJacobsonRing k _

lemma normalization_zero [CharZero k] (S : Finset (MaximalSpectrum A)) :
    ∃ t : A, (aeval (R := k) t).Finite ∧ ∀ m ∈ S, t ∈ m.asIdeal := by
  let f : A →ₗ[k] ((m : S) → A ⧸ m.val.asIdeal) :=
    .pi fun _ => (Ideal.Quotient.mkₐ k _).toLinearMap
  have (m : S) : Module.Finite k (A ⧸ m.val.asIdeal) := finite_quotient ..
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t, ht⟩ := normalization k A
  obtain ⟨N, -, h⟩ := power_finite ht (Module.Finite.fg_top.map g)
  let y := f.rangeRestrict (t^N)
  refine ⟨_, h (-g y) (neg_mem (mem_map_of_mem mem_top)), ?_⟩
  have hz : f (t^N + -g y) = 0 := by
    rw [map_add, map_neg, ← sub_eq_add_neg, sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hg y).symm
  exact fun m hm => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz ⟨m, hm⟩)

end

variable (k) in
def Good (x : A) (m : Ideal A) : Prop :=
  ∃ d : Derivation k A A, d x ∉ m

local instance qFieldHere2 : OAI.projectionType (@Ideal.Quotient.field) := @Ideal.Quotient.field

section

variable (k) [SmoothCurve k A]

variable (A) in
lemma dual_family :
    ∃ (n : ℕ) (w : Fin n → Ω[A⁄k]) (d : Fin n → Derivation k A A),
      ∀ x, D k A x = ∑ i, d i x • w i := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A Ω[A⁄k]
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, fun i => f (Pi.single i 1),
    fun i => ((LinearMap.proj i).comp g).compDer (D k A), fun x => ?_⟩
  change _ = ∑ i, g (D k A x) i • f (Pi.single i 1)
  conv => lhs; rw [← LinearMap.id_apply (R := A) (D k A x), ← hg]
  simp_rw [← map_smul, ← map_sum, LinearMap.comp_apply]
  congr 1
  ext j
  simp [Pi.single_apply]

lemma exists_good (m : Ideal A) [m.IsMaximal] : ∃ x, Good k x m := by
  obtain ⟨n, w, d, h⟩ := dual_family k A
  by_contra! hh
  let K := A ⧸ m
  have := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank K (K ⊗[A] Ω[A⁄k]) by rw [rank_one k A]; exact Nat.zero_lt_one)
  obtain ⟨y, hy⟩ := exists_ne (0 : K ⊗[A] Ω[A⁄k])
  apply hy
  clear hy
  induction y with
  | add y z hy hz => rw [hy, hz, add_zero]
  | tmul a v =>
    induction v using omega_induction with
    | add v v' hv hv' => rw [tmul_add, hv, hv', add_zero]
    | term b x =>
      rw [← smul_tmul, h x, tmul_sum]
      apply Finset.sum_eq_zero
      intro i _
      have hz : algebraMap A K (d i x) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (not_not.mp fun hn => hh x ⟨d i, hn⟩)
      rw [← smul_tmul, Algebra.smul_def (d i x), hz, zero_mul, zero_tmul]

variable [CharZero k]

lemma exists_good_zero (m : Ideal A) [m.IsMaximal] :
    ∃ x ∈ m, Good k x m := by
  obtain ⟨x, d, hd⟩ := exists_good k m
  let q := Ideal.Quotient.mkₐ k m
  let p := minpoly k (q x)
  have := finite_quotient k m
  have h : aeval (q x) p = 0 := minpoly.aeval ..
  refine ⟨aeval x p, Ideal.Quotient.eq_zero_iff_mem.mp
    (show q _ = 0 by rw [← aeval_algHom_apply]; exact h), d, ?_⟩
  suffices q (d (aeval x p)) ≠ 0 from fun h => this (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  rw [d.map_aeval, smul_eq_mul, map_mul, ← aeval_algHom_apply]
  exact mul_ne_zero ((minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := k) (q x))).separable
    |>.aeval_derivative_ne_zero h)
    (fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h))

lemma simultaneous (S : Set (Ideal A)) [Finite S]
    (hm : ∀ m ∈ S, m.IsMaximal) :
    ∃ x : A, ∀ m ∈ S, x ∈ m ∧ Good k x m := by
  have (m : S) : m.val.IsMaximal := hm _ m.property
  have pair : Pairwise (Function.onFun IsCoprime fun m : S => m.val ^ 2) :=
    fun _ _ h => (Ideal.isCoprime_of_isMaximal (Subtype.val_injective.ne h)).pow
  choose y hy using fun m : S => exists_good_zero k m.val
  obtain ⟨x, hx⟩ := (Ideal.quotientInfRingEquivPiQuotient _ pair).surjective
    (fun m => Ideal.Quotient.mk _ (y m))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨x, fun m hm => ?_⟩
  let i : S := ⟨m, hm⟩
  have eq : x - y i ∈ m ^ 2 := Ideal.Quotient.eq.mp (congrFun hx i)
  obtain ⟨h, d, hd⟩ := hy i
  refine ⟨?_, d, fun hx => hd ?_⟩
  · exact sub_add_cancel x (y i) ▸ m.add_mem (Ideal.pow_le_self (by decide) eq) h
  suffices d (x - y i) ∈ m by
    simpa only [map_sub, sub_sub_cancel] using m.sub_mem hx this
  rw [pow_two] at eq
  exact Submodule.mul_induction_on (C := fun z => d z ∈ m) eq
    (fun a ha b hb => d.leibniz a b ▸ m.add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb))
    (fun a b ha hb => map_add d a b ▸ m.add_mem ha hb)

end

lemma fiber_zero {t : A} (ht : (aeval (R := k) t).Finite) :
    {m : Ideal A | m.IsPrime ∧ t ∈ m}.Finite ∧
    ∀ m : Ideal A, m.IsPrime → t ∈ m → m.IsMaximal := by
  let := (aeval (R := k) t).toRingHom.toAlgebra
  have : Module.Finite k[X] A := ht
  let I := RingHom.ker (evalRingHom (0:k))
  have hI : I.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun x => ⟨C x, eval_C⟩
  have eq (m : Ideal A) (hm : m.IsPrime) (h : t ∈ m) :
      I = m.comap (algebraMap k[X] A) := by
    apply hI.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    unfold I
    rw [ker_evalRingHom, map_zero, sub_zero, Ideal.span_singleton_le_iff_mem]
    show aeval t (X : k[X]) ∈ m
    rwa [aeval_X]
  refine ⟨(Algebra.QuasiFinite.finite_primesOver (S := A) I).subset ?_, fun m hm h =>
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under m (eq m hm h ▸ hI)⟩
  exact fun m h => ⟨h.1, ⟨eq m h.1 h.2⟩⟩

section

variable (k) [SmoothCurve k A] [CharZero k]

/-- Generic pencil away from base points. -/
lemma pencil (r g : A) :
    ∃ c : k, c ≠ 0 ∧ ∀ m : Ideal A, m.IsMaximal → r + c • g ∈ m →
      g ∉ m → Good k (r + c • g) m := by
  by_contra! H
  let S := ({0}ᶜ : Set k)
  choose m hm hr hg bad using fun c : S => H c.val c.property
  let R := (c : S) → A ⧸ m c
  let f : A →ₐ[k] R := AlgHom.pi (fun c => Ideal.Quotient.mkₐ k _)
  let z : R := fun c => algebraMap _ _ c.val
  have rel (a b : A) (h : ∀ c : S, a + c.val • b ∈ m c) : f a + z * f b = 0 := by
    funext c
    have := Ideal.Quotient.eq_zero_iff_mem.mpr (h c)
    change Ideal.Quotient.mkₐ k _ (_ + _ • _) = 0 at this
    rw [map_add, map_smul, Algebra.smul_def] at this
    exact this
  obtain ⟨n, w, d, hd⟩ := dual_family k A
  have lin : D k R (f r) + z • D k R (f g) = 0 := by
    rw [← omegaMap_D, ← omegaMap_D, hd r, hd g, map_sum, map_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [omegaMap_smul, omegaMap_smul, ← mul_smul, ← add_smul, rel, zero_smul]
    intro c
    rw [← Derivation.map_smul, ← map_add]
    exact not_not.mp fun hn => bad c ⟨d i, hn⟩
  have add := congrArg (D k R) (rel _ _ hr)
  rw [map_add, Derivation.leibniz, ← add_assoc, lin, zero_add, map_zero] at add
  let inv : R := fun c => (f g c)⁻¹
  have inv_mul : inv * f g = 1 :=
    funext fun c => inv_mul_cancel₀ (show f g c ≠ 0 from
      fun h => hg c (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have dz : D k R z = 0 := by rw [← one_smul R (D k R z), ← inv_mul, mul_smul, add, smul_zero]
  obtain ⟨p, hp, hp'⟩ := algebraic_of_D_zero dz
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  refine hp (p.eq_zero_of_infinite_isRoot ((show S.Infinite from
    (Set.finite_singleton _).infinite_compl).mono ?_))
  intro x hx
  let c : S := ⟨x, hx⟩
  have hz := congrArg (Pi.evalAlgHom k _ c) hp'
  rw [map_zero, ← aeval_algHom_apply, show Pi.evalAlgHom k _ c z = algebraMap _ _ x from rfl,
    aeval_algebraMap_apply] at hz
  exact (map_eq_zero _).mp hz

lemma finite_simple (S : Finset (MaximalSpectrum A)) :
    ∃ z : A, (aeval (R := k) z).Finite ∧ (∀ m ∈ S, z ∈ m.asIdeal) ∧
      ∀ m : Ideal A, m.IsPrime → z ∈ m → Good k z m := by
  obtain ⟨t, ht, hS⟩ := normalization_zero k S
  obtain ⟨hf, hm⟩ := fiber_zero ht
  have := hf.to_subtype
  obtain ⟨g, hg⟩ := simultaneous k {m : Ideal A | m.IsPrime ∧ t ∈ m}
    (fun m h => hm m h.1 h.2)
  obtain ⟨N, hN, h⟩ := power_finite ht (Submodule.fg_span_singleton g)
  obtain ⟨c, hc, hgen⟩ := pencil k (t^N) g
  have fin := h (c • g) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine ⟨_, fin, fun m hM => ?_, fun m hp hz => ?_⟩
  · have ht := hS m hM
    exact add_mem (Ideal.pow_mem_of_mem _ ht _ (by omega))
      (Submodule.smul_of_tower_mem _ _ (hg _ ⟨inferInstance, ht⟩).1)
  · by_cases hmg : g ∈ m
    · have hmt : t ∈ m := hp.mem_of_pow_mem N (by
        simpa using m.sub_mem hz (m.smul_of_tower_mem c hmg))
      obtain ⟨d, hd⟩ := (hg m ⟨hp, hmt⟩).2
      refine ⟨d, fun hz' => hd ?_⟩
      have hdt : d (t^N) ∈ m := by
        rw [d.leibniz_pow, smul_eq_mul]
        exact nsmul_mem (m.mul_mem_right _ (m.pow_mem_of_mem hmt _ (by omega))) N
      rw [map_add, d.map_smul] at hz'
      simpa only [add_sub_cancel_left, inv_smul_smul₀ hc] using
        m.smul_of_tower_mem (c⁻¹) (m.sub_mem hz' hdt)
    · exact hgen m ((fiber_zero fin).2 m hp hz) hz hmg

end

lemma etale_of_mapBaseChange (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra.FormallySmooth R T] (h : Function.Bijective (mapBaseChange R S T)) :
    Algebra.FormallyEtale S T := by
  constructor
  · suffices h0 : ∀ x : Ω[T⁄S], x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    obtain ⟨y, rfl⟩ := map_surjective R S T x
    exact (exact_mapBaseChange_map R S T y).mpr (h.2 y)
  · suffices h0 : ∀ x : Algebra.H1Cotangent S T, x = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    intro x
    have hz : Algebra.H1Cotangent.δ R S T x = 0 := h.1 (by
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange ..).mpr ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ ..).mp hz
    rw [Subsingleton.elim y 0, map_zero]

lemma unit_bijective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (f : M →ₗ[R] R) (x : M) (h : IsUnit (f x)) : Function.Bijective f := by
  refine ⟨(injective_iff_map_eq_zero f).mpr fun y hy => ?_, fun r => ?_⟩
  · have eq := congrArg f (show e y • x = e x • y by
      apply e.injective; rw [map_smul, map_smul]; exact mul_comm ..)
    rw [map_smul, map_smul, hy, smul_zero, smul_eq_mul] at eq
    apply e.injective
    rw [map_zero]
    exact h.mul_left_eq_zero.mp eq
  · obtain ⟨c, rfl⟩ := h.dvd (a := r)
    exact ⟨c • x, by rw [map_smul]; exact mul_comm ..⟩

section

variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]

lemma mem_etale (p : PrimeSpectrum A) (h : Good k (algebraMap k[X] A X) p.asIdeal) :
    p ∈ Algebra.etaleLocus k[X] A := by
  obtain ⟨d, hd⟩ := h
  let R := Localization.AtPrime p.asIdeal
  have : Algebra.FormallyEtale A R := .of_isLocalization p.asIdeal.primeCompl
  have : Algebra.FormallySmooth k R := .comp k A R
  change Algebra.FormallyEtale k[X] R
  apply etale_of_mapBaseChange k k[X] R
  let e := tensorKaehlerEquivOfFormallyEtale k A R
  let φ₀ := ((Algebra.linearMap A R).comp d.liftKaehlerDifferential).liftBaseChange R
  let φ := φ₀.comp e.symm.toLinearMap
  let f := mapBaseChange k k[X] R
  let x := (1:R) ⊗ₜ[k[X]] D k k[X] X
  have hu : IsUnit (φ (f x)) := by
    unfold φ φ₀ e f x
    rw [mapBaseChange_tmul, map_D, one_smul, IsScalarTower.algebraMap_apply k[X] A R,
      LinearMap.comp_apply, LinearEquiv.coe_coe,
      tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
      LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
      Derivation.liftKaehlerDifferential_comp_D]
    exact IsLocalization.map_units R (⟨_, hd⟩ : p.asIdeal.primeCompl)
  have hφ : Function.Bijective φ := by
    have : Module.Free R (R ⊗[A] Ω[A⁄k]) := Module.free_of_flat_of_isLocalRing
    refine unit_bijective (e.symm.trans (LinearEquiv.ofFinrankEq _ _ ?_)) φ (f x) hu
    rw [rank_one k A R, Module.finrank_self]
  have hf := unit_bijective ((LinearEquiv.baseChange _ R _ _ (polynomialEquiv k)).trans
    (AlgebraTensorModule.rid _ _ _)) (φ.comp f) x hu
  exact ⟨fun _ _ h => hf.1 (congrArg φ h), fun y =>
    (hf.2 (φ y)).imp fun _ h => hφ.1 h⟩

end

section

variable [SmoothCurve k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A]

lemma open_etale (h : ∀ m : Ideal A, m.IsPrime → algebraMap k[X] A X ∈ m →
    Good k (algebraMap k[X] A X) m) :
    ∃ L : Line k, L.d.eval 0 ≠ 0 ∧ L.d.eval 1 = 0 ∧ L.d.eval (-1) = 0 ∧
      Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A L.d)) := by
  have : Algebra.FinitePresentation k[X] A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let bad := PrimeSpectrum.comap (algebraMap k[X] A) '' (Algebra.etaleLocus k[X] A)ᶜ
  have hb : IsClosed bad := PrimeSpectrum.isClosedMap_comap_of_isIntegral _
    (Algebra.isIntegral_def.mp inferInstance) _ Algebra.isOpen_etaleLocus.isClosed_compl
  let zero : PrimeSpectrum k[X] := ⟨RingHom.ker (evalRingHom 0), RingHom.ker_isPrime _⟩
  have hz : zero ∈ badᶜ := by
    rintro ⟨p, hp, e⟩
    refine hp (mem_etale p (h p.asIdeal p.isPrime ?_))
    change X ∈ (PrimeSpectrum.comap (algebraMap k[X] A) p).asIdeal
    rw [e]
    exact eval_X
  obtain ⟨_, ⟨p, rfl⟩, hp, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz hb.isOpen_compl
  let d := p * (X ^ 2 - 1)
  have hd : d.eval 0 ≠ 0 := by simpa [d] using (show p.eval 0 ≠ 0 from hp)
  suffices he : Algebra.Etale k[X] (Localization.Away (algebraMap k[X] A d)) from
    ⟨⟨d, fun e => hd (by rw [e, eval_zero])⟩, hd, by show d.eval _ = _; simp [d],
      by show d.eval _ = _; simp [d], he⟩
  refine Algebra.basicOpen_subset_etaleLocus_iff_etale.mp fun q hq => ?_
  by_contra hn
  have hd' : d ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal := hq
  have hp' : p ∉ (PrimeSpectrum.comap (algebraMap k[X] A) q).asIdeal :=
    fun hm => hd' (Ideal.mul_mem_right _ _ hm)
  exact hsub hp' ⟨q, hn, rfl⟩

end

local instance fieldb509p0 : OAI.projectionType (@Algebra.TensorProduct.rightAlgebra) := @Algebra.TensorProduct.rightAlgebra

lemma projection [SmoothCurve k A] [CharZero k] (S : Finset (MaximalSpectrum A)) :
    ∃ P : Projection k A, ∀ m ∈ S, P.t ∈ m.asIdeal := by
  obtain ⟨z, hfin, hS, h⟩ := finite_simple k S
  let := (aeval (R := k) z).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A := .of_algebraMap_eq fun r => ((aeval z).commutes r).symm
  have : Module.Finite k[X] A := hfin
  have hz : algebraMap k[X] A X = z := aeval_X ..
  obtain ⟨L, h0, h1, h2, het⟩ := open_etale (by simpa only [hz] using h)
    (k := k) (A := A)
  let B := L.R ⊗[k[X]] A
  let s := algebraMap k[X] A L.d
  have : IsLocalization.Away s B := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      IsLocalization.tensorRight (S := A) L.R (Submonoid.powers L.d)
  have : Algebra.Etale k[X] B := .of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) B).restrictScalars k[X])
  have : Algebra.Etale k[X] L.R := .of_isLocalizationAway L.d
  have : Algebra.Etale L.R B := .of_restrictScalars k[X] _ _
  have : IsScalarTower k A B := IsScalarTower.to₁₃₄ k k[X] A B
  let C : Cover L := { carrier := B }
  refine ⟨{ t := z
            finite := hfin
            L := L
            B := C
            alg := inferInstanceAs (Algebra A B)
            tower := inferInstanceAs (IsScalarTower k A B)
            t_map := ?_
            away := inferInstanceAs (IsLocalization.Away s B)
            good := h0
            one := h1
            neg_one := h2 }, hS⟩
  rw [C.t_eq]
  change algebraMap A B z = algebraMap k[X] B X
  exact (congrArg _ hz.symm).trans (IsScalarTower.algebraMap_apply k[X] A B X).symm

end ProjectionProof

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

lemma Projection.notMem (P : Projection k A) {m : Ideal A} [m.IsPrime]
    (h : P.t ∈ m) : P.s ∉ m := by
  let K := m.ResidueField
  let x : Sol (algebraMap k K) A :=
    ⟨algebraMap A K, fun a => (IsScalarTower.algebraMap_apply k A K a).symm⟩
  have hz : P.z x = 0 := Ideal.algebraMap_residueField_eq_zero.mpr h
  exact fun hs => P.ne_zero_of_z hz (Ideal.algebraMap_residueField_eq_zero.mpr hs)

variable (k) [CharZero k] [SmoothCurve k A]

/-- Make the shrinking contain a given finite set of primes. -/
theorem projection_at (S : Finset (PrimeSpectrum A)) :
    ∃ P : Projection k A, ∀ p ∈ S, P.s ∉ p.asIdeal := by
  classical
  have h (p : PrimeSpectrum A) : ∃ m : MaximalSpectrum A, p.asIdeal ≤ m.asIdeal := by
    obtain ⟨m, hm, h⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
    exact ⟨⟨m, hm⟩, h⟩
  choose m hm using h
  obtain ⟨P, hP⟩ := ProjectionProof.projection (k := k) (S.image m)
  exact ⟨P, fun p hp hs =>
    P.notMem (hP (m p) (Finset.mem_image_of_mem _ hp)) (hm p hs)⟩

theorem Shrinking.assemblyStep : Shrinking where
  projection _ _ _ _ _ _ _ := ProjectionProof.projection
  inside k A _ _ _ _ _ p hp x hx := by
    let R := Localization.Away x
    let q := p.map (algebraMap A R)
    have hq : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
      (Submonoid.powers x) _ _ hp (by
        rw [Set.disjoint_left]
        rintro _ ⟨n, rfl⟩ hn
        exact hx (hp.mem_of_pow_mem n hn))
    obtain ⟨P, hP⟩ := projection_at k ({⟨q, hq⟩} : Finset (PrimeSpectrum R))
    let : Algebra A P.B := Algebra.compHom P.B (algebraMap A R)
    have : IsScalarTower A R P.B := .of_algebraMap_eq fun _ => rfl
    obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj x P.s
    have hass : Associated P.s (algebraMap A R z) :=
      ⟨((IsLocalization.Away.algebraMap_isUnit (S := R) x).pow n).unit, hz⟩
    refine ⟨_, P.B, inferInstance, x*z, IsScalarTower.to₁₂₄ k A R P.B,
      IsLocalization.Away.mul_of_associated x z _ hass.symm, dvd_mul_right ..,
      hp.mul_notMem hx ?_⟩
    exact fun h => hP ⟨q, hq⟩ (Finset.mem_singleton_self _) (q.mem_of_dvd
      hass.symm.dvd (Ideal.mem_map_of_mem _ h))

end OAI.NumberTheory.Transcendence.Curves

end
end

-- OAI.NumberTheory.Transcendence.Curves.Patching
section

/-!
# Patching curves by a pair of projections

A pair of principal opens covering the curve can be chosen via projections,
i.e., each is given as a cover of a punctured line. We give an explicit
equalizer diagram for functions and forms and package overlap algebras for
convenient use avoiding instance diamonds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

section Points

variable {k A K : Type*} [Field k] [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

theorem Sol.exists_over_maximal (ι : k →+* K) (m : Ideal A) [m.IsMaximal] :
    ∃ x : Sol ι A, RingHom.ker x = m := by
  let := ι.toAlgebra
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let f : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨Sol.equivAlgHom.symm (f.comp (Ideal.Quotient.mkₐ k m)), ?_⟩
  ext x
  change f (Ideal.Quotient.mk m x) = 0 ↔ _
  rw [map_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

/-- Nullstellensatz for points. -/
theorem Sol.eq_of_forall [IsReduced A] (ι : k →+* K) {a b : A}
    (h : ∀ x : Sol ι A, x a = x b) : a = b := by
  have hj : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  suffices a - b ∈ (⊥ : Ideal A) from sub_eq_zero.mp this
  rw [← isJacobsonRing_iff.mp hj ⊥ Ideal.isRadical_bot]
  refine Ideal.mem_sInf.mpr fun m hm => ?_
  have : m.IsMaximal := hm.2
  obtain ⟨x, rfl⟩ := Sol.exists_over_maximal ι m
  exact RingHom.mem_ker.mpr (by rw [map_sub, h x, sub_self])

theorem Sol.coprime_of_forall (ι : k →+* K) {a b : A}
    (h : ∀ x : Sol ι A, x a = 0 → x b ≠ 0) : IsCoprime a b := by
  suffices Ideal.span {a, b} = ⊤ from Ideal.mem_span_pair.mp
    ((Ideal.eq_top_iff_one _).mp this)
  by_contra hn
  obtain ⟨m, hm, hsub⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨x, rfl⟩ := Sol.exists_over_maximal ι m
  exact h x (hsub (Ideal.subset_span (by simp))) (hsub (Ideal.subset_span (by simp)))

end Points

namespace Curves

section ModuleMV

variable {R M N P Q : Type*} [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module R M] [Module R N] [Module R P] [Module R Q]

open Submonoid

theorem mv_inj {s t : R} (h : IsCoprime s t)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    {x y} (hf : f x = f y) (hg : g x = g y) : x = y := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := powers s) hf
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := powers t) hg
  change s^n • x = s^n • y at hn
  change t^m • x = t^m • y at hm
  obtain ⟨a, b, e⟩ := h.pow (m := n) (n := m)
  rw [← one_smul R x, ← one_smul R y, ← e]
  simp only [add_smul, mul_smul, hn, hm]

theorem mv_surj {s t : R} (h : IsCoprime s t)
    (f : N →ₗ[R] Q) (g : P →ₗ[R] Q)
    [IsLocalizedModule (powers t) f] [IsLocalizedModule (powers s) g]
    (x : Q) : ∃ y z, x = f y + g z := by
  obtain ⟨⟨y, _, m, rfl⟩, hm⟩ := IsLocalizedModule.surj (powers t) f x
  obtain ⟨⟨z, _, n, rfl⟩, hn⟩ := IsLocalizedModule.surj (powers s) g x
  change t^m • x = f y at hm
  change s^n • x = g z at hn
  obtain ⟨a, b, e⟩ := h.symm.pow (m := m) (n := n)
  refine ⟨a • y, b • z, ?_⟩
  rw [map_smul, map_smul, ← hm, ← hn, ← mul_smul, ← mul_smul, ← add_smul, e, one_smul]

private theorem mv_half (s : R)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (f' : N →ₗ[R] Q) (g' : P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers s) g']
    (comm : ∀ z, f' (f z) = g' (g z)) {x y} (eq : f' x = g' y) :
    ∃ (k : ℕ) (z : M), f z = s^k • x ∧ g z = s^k • y := by
  obtain ⟨⟨z, _, n, rfl⟩, hz⟩ := IsLocalizedModule.surj (powers s) f x
  change s^n • x = f z at hz
  have hg : g' (g z) = g' (s^n • y) := by rw [← comm, ← hz, map_smul, map_smul, eq]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalizedModule.exists_of_eq (S := powers s) hg
  refine ⟨m+n, s^m • z, ?_, ?_⟩
  · rw [map_smul, pow_add, mul_smul, hz]
  · rw [map_smul, pow_add, mul_smul]; exact hm

theorem mv_glue {s t : R} (h : IsCoprime s t)
    (f : M →ₗ[R] N) (g : M →ₗ[R] P) (f' : N →ₗ[R] Q) (g' : P →ₗ[R] Q)
    [IsLocalizedModule (powers s) f] [IsLocalizedModule (powers t) g]
    [IsLocalizedModule (powers t) f'] [IsLocalizedModule (powers s) g']
    (comm : ∀ z, f' (f z) = g' (g z)) {x y} (eq : f' x = g' y) :
    ∃ z, f z = x ∧ g z = y := by
  obtain ⟨n, z, hx, hy⟩ := mv_half s f g f' g' comm eq
  obtain ⟨m, w, hy', hx'⟩ := mv_half t g f g' f' (fun a => (comm a).symm) eq.symm
  obtain ⟨a, b, e⟩ := h.pow (m := n) (n := m)
  refine ⟨a • z + b • w, ?_, ?_⟩ <;>
    simp only [map_add, map_smul, hx, hx', hy, hy', ← mul_smul, ← add_smul, e, one_smul]

end ModuleMV

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

namespace Projection

/-- Covering by two projections with overlap algebra. Kept abstract to avoid diamonds. -/
structure Pair (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  P : Projection k A
  Q : Projection k A
  coprime : IsCoprime P.s Q.s
  R : Type
  [ring : CommRing R]
  [base : Algebra k R]
  [alg : Algebra A R]
  [left : Algebra P.B R]
  [right : Algebra Q.B R]
  [tower : IsScalarTower k A R]
  [towerLeft : IsScalarTower A P.B R]
  [towerRight : IsScalarTower A Q.B R]
  [locLeft : IsLocalization.Away (algebraMap A P.B Q.s) R]
  [locRight : IsLocalization.Away (algebraMap A Q.B P.s) R]

open TensorProduct

local instance fieldb510p0 : OAI.projectionType (@Algebra.TensorProduct.rightAlgebra) := @Algebra.TensorProduct.rightAlgebra in
lemma exists_pair (P Q : Projection k A) (h : IsCoprime P.s Q.s) :
    ∃ T : Pair k A, T.P = P ∧ T.Q = Q :=
  ⟨{ P := P
     Q := Q
     coprime := h
     R := P.B ⊗[A] Q.B
     tower := IsScalarTower.to₁₂₄ k A P.B _
     locLeft := by
       simpa only [Algebra.algebraMapSubmonoid_powers] using
         IsLocalization.tensor (S := P.B) Q.B (Submonoid.powers Q.s)
     locRight := by
       simpa only [Algebra.algebraMapSubmonoid_powers] using
         IsLocalization.tensorRight (S := Q.B) P.B (Submonoid.powers P.s) },
    rfl, rfl⟩

namespace Pair

instance fieldb510p1 : OAI.projectionType (@ring) := @ring
instance fieldb510p2 : OAI.projectionType (@base) := @base
instance fieldb510p3 : OAI.projectionType (@alg) := @alg
instance fieldb510p4 : OAI.projectionType (@left) := @left
instance fieldb510p5 : OAI.projectionType (@right) := @right
instance fieldb510p6 : OAI.projectionType (@tower) := @tower
instance fieldb510p7 : OAI.projectionType (@towerLeft) := @towerLeft
instance fieldb510p8 : OAI.projectionType (@towerRight) := @towerRight
instance fieldb510p9 : OAI.projectionType (@locLeft) := @locLeft
instance fieldb510p10 : OAI.projectionType (@locRight) := @locRight

variable (T : Pair k A)

instance : IsScalarTower k T.P.B T.R := IsScalarTower.to₁₃₄ k A _ _
instance : IsScalarTower k T.Q.B T.R := IsScalarTower.to₁₃₄ k A _ _

instance : SmoothCurve k T.R := by
  have : Algebra.Etale T.P.B T.R :=
    .of_isLocalizationAway (algebraMap A T.P.B T.Q.s)
  exact SmoothCurve.of_etale k T.P.B _

instance : IsLocalization.Away (T.Q.s * T.P.s) T.R :=
  IsLocalization.Away.mul T.P.B _ _ _

lemma ext_funcs {a b : A}
    (h : algebraMap A T.P.B a = algebraMap A T.P.B b)
    (h' : algebraMap A T.Q.B a = algebraMap A T.Q.B b) :
    a = b :=
  mv_inj T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B) h h'

open Submonoid

private lemma locFunc {B R : Type} [CommRing B] [CommRing R]
    [Algebra A B] [Algebra A R] [Algebra B R] [IsScalarTower A B R]
    (s : A) [IsLocalization.Away (algebraMap A B s) R] :
    IsLocalizedModule (powers s) ((Algebra.linearMap B R).restrictScalars A) :=
  IsLocalizedModule.restrictScalars_powers s _

local instance fieldb510p11 : OAI.projectionType (@locFunc) := @locFunc

lemma glue_funcs {p : T.P.B} {q : T.Q.B}
    (h : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q) :
    ∃ a : A, algebraMap A T.P.B a = p ∧ algebraMap A T.Q.B a = q :=
  mv_glue T.coprime (Algebra.linearMap A T.P.B) (Algebra.linearMap A T.Q.B)
    ((Algebra.linearMap T.P.B T.R).restrictScalars A)
    ((Algebra.linearMap T.Q.B T.R).restrictScalars A)
    (fun a => (IsScalarTower.algebraMap_apply A T.P.B T.R a).symm.trans
      (IsScalarTower.algebraMap_apply A T.Q.B T.R a)) h

lemma split_funcs (x : T.R) :
    ∃ p q, x = algebraMap T.P.B T.R p + algebraMap T.Q.B T.R q :=
  mv_surj T.coprime ((Algebra.linearMap T.P.B T.R).restrictScalars A)
    ((Algebra.linearMap T.Q.B T.R).restrictScalars A) x

end Pair
end Projection

section Pull
variable (k A B R : Type) [Field k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R] [Algebra A B] [Algebra B R] [Algebra A R]
  [IsScalarTower k A B] [IsScalarTower k B R] [IsScalarTower k A R] [IsScalarTower A B R]

local instance fieldb510p12 : OAI.projectionType (@SMulCommClass.of_commMonoid) := @SMulCommClass.of_commMonoid
open KaehlerDifferential

/-- Differential pullback in a tower. -/
abbrev omegaPull : Ω[A⁄k] →ₗ[A] Ω[B⁄k] := KaehlerDifferential.map k k A B

lemma omegaMap_eq_pull (w) : omegaMap (IsScalarTower.toAlgHom k A B) w = omegaPull k A B w := by
  rw [omegaMap, omegaMapTo_toAlgHom]
  rfl

lemma omegaPull_D (a : A) :
    omegaPull k A B (D k A a) = D k B (algebraMap A B a) :=
  map_D k k A B a

lemma omegaPull_tower (w) :
    omegaPull k B R (omegaPull k A B w) = omegaPull k A R w := by
  rw [← omegaMap_eq_pull, ← omegaMap_eq_pull, ← omegaMap_eq_pull, ← omegaMap_comp]
  apply congrArg (fun f => omegaMap f w)
  exact AlgHom.ext fun a => (IsScalarTower.algebraMap_apply A B R a).symm

omit [Algebra k A] [IsScalarTower k A B] [IsScalarTower k A R] in
private lemma locForm (s : A) [IsLocalization.Away (algebraMap A B s) R] :
    IsLocalizedModule (Submonoid.powers s) ((omegaPull k B R).restrictScalars A) :=
  IsLocalizedModule.restrictScalars_powers s _

end Pull

namespace Projection.Pair

variable (T : Projection.Pair k A)

local instance fieldb510p13 : OAI.projectionType (@locForm) := @locForm

open KaehlerDifferential

lemma ext_forms {a b : Ω[A⁄k]}
    (h : omegaPull k A T.P.B a = omegaPull k A T.P.B b)
    (h' : omegaPull k A T.Q.B a = omegaPull k A T.Q.B b) :
    a = b :=
  mv_inj T.coprime (omegaPull k A T.P.B) (omegaPull k A T.Q.B) h h'

lemma glue_forms {p : Ω[T.P.B⁄k]} {q : Ω[T.Q.B⁄k]}
    (h : omegaPull k T.P.B T.R p = omegaPull k T.Q.B T.R q) :
    ∃ a : Ω[A⁄k], omegaPull k A T.P.B a = p ∧ omegaPull k A T.Q.B a = q :=
  mv_glue T.coprime (omegaPull k A T.P.B) (omegaPull k A T.Q.B)
    ((omegaPull k T.P.B T.R).restrictScalars A) ((omegaPull k T.Q.B T.R).restrictScalars A)
    (fun a => (omegaPull_tower k A T.P.B T.R a).trans
      (omegaPull_tower k A T.Q.B T.R a).symm) h

variable [SmoothCurve k A] (ι : k →+* ℂ)

lemma connected_iff [CurveTopo] :
    ConnectedSpace (Sol ι T.R) ↔ ConnectedSpace (Sol ι A) := by
  refine (CurveTopo.finite (Sol.restrictC A)
    (Sol.isOpenEmbedding_restrict_away T.R (T.Q.s*T.P.s)) ?_).2.1
  have hp := T.P.finite_compl ι
  have hq := T.Q.finite_compl ι
  rw [Sol.range_restrict_away T.P.s] at hp
  rw [Sol.range_restrict_away T.Q.s] at hq
  rw [Sol.coe_restrictC, Sol.range_restrict_away (T.Q.s*T.P.s)]
  refine (hq.union hp).subset ?_
  rw [← Set.compl_inter]
  exact Set.compl_subset_compl.mpr fun x h =>
    show IsUnit (x (T.Q.s*T.P.s)) from map_mul x _ _ ▸ IsUnit.mul h.1 h.2

/-- A covering pair of projections including a finite set of complex points
in the overlap. -/
lemma exists_through (S : Finset (Sol ι A)) :
    ∃ T : Pair k A, ∀ x ∈ S, ∃ y : Sol ι T.R, y.restrict A = x := by
  classical
  have : CharZero k := ι.charZero
  let pt (x : Sol ι A) : PrimeSpectrum A := ⟨RingHom.ker x, RingHom.ker_isPrime _⟩
  obtain ⟨P, hP⟩ := projection_at k (S.image pt)
  have hf := P.finite_compl ι
  rw [Sol.range_restrict_away P.s] at hf
  obtain ⟨Q, hQ⟩ := projection_at k ((S ∪ hf.toFinset).image pt)
  have cop : IsCoprime P.s Q.s := by
    refine Sol.coprime_of_forall ι fun x hx =>
      hQ (pt x) (Finset.mem_image_of_mem pt (Finset.mem_union_right _ (hf.mem_toFinset.mpr ?_)))
    exact fun h => (show IsUnit (x P.s) from h).ne_zero hx
  obtain ⟨T, hp, hq⟩ := exists_pair P Q cop
  refine ⟨T, fun x hx => ?_⟩
  change x ∈ Set.range (Sol.restrict A (B := T.R))
  rw [Sol.range_restrict_away (T.Q.s * T.P.s), hp, hq]
  rw [Set.mem_ofPred, map_mul]
  exact IsUnit.mul
    (isUnit_iff_ne_zero.mpr (hQ (pt x) (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx))))
    (isUnit_iff_ne_zero.mpr (hP (pt x) (Finset.mem_image_of_mem _ hx)))

end Projection.Pair

open TensorProduct

lemma Cover.reduced {L : Line k} (B : Cover L) : IsReduced B := by
  let K := FractionRing L.R
  have := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[L.R] B)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : B →ₐ[L.R] K ⊗[L.R] B)
    (Module.Flat.tensorProduct_mk_injective ..)

lemma reduced_curve (ι : k →+* ℂ) [SmoothCurve k A] : IsReduced A := by
  obtain ⟨T, -⟩ := Projection.Pair.exists_through ι (A := A) ∅
  have := T.P.B.reduced
  have := T.Q.B.reduced
  refine ⟨fun x hx => T.ext_funcs ?_ ?_⟩
  · rw [map_zero]; exact (hx.map _).eq_zero
  · rw [map_zero]; exact (hx.map _).eq_zero

lemma ext_points [SmoothCurve k A] (ι : k →+* ℂ) {a b : A}
    (h : ∀ x : Sol ι A, x a = x b) : a = b :=
  have := reduced_curve ι (A := A)
  Sol.eq_of_forall ι h

end Curves
end OAI.NumberTheory.Transcendence

end
end
end
