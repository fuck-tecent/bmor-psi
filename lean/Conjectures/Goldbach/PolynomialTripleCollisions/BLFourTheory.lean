import Conjectures.Goldbach.PolynomialTripleCollisions.BLFourAffine
import Conjectures.Goldbach.PolynomialTripleCollisions.BLFourBase
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.NumberTheory.FunctionField
import Mathlib.Order.Int.LeastGreatest
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
License copy in the accompanying distribution and at https://www.apache.org/licenses/LICENSE-2.0.txt
This edition groups the component proofs into ordinary modules for version 4.36.
The constant field is generalized to any algebraically closed field of characteristic zero.
Declarations use explicit constants, local instances and ordinary structure constructors.
Original paths and further changes are recorded at the start of each component.
-/

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/AffineChart.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Affine charts

Take the normalization of the affine line in the function field,
using Mathlib's function field and integral closure theory.
-/

section
noncomputable section

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

namespace FunctionField

open Polynomial Module
open scoped IntermediateField

variable {F : Type} [Field F] [Algebra K F]

/-- Some desired properties of an affine chart (additional
hypotheses such as Dedekind are generally used with this). -/
structure Chart (x : F) (A : Subalgebra K F) : Prop where
  mem : x ∈ A
  not_field : ¬ IsField A
  integral {S : Subalgebra K F} : x ∈ S → ∀ {y}, y ∈ A → IsIntegral S y

variable {x : F} {A : Subalgebra K F}

theorem Chart.le_O (ha : Chart x A) {P : Place K F} (hx : P.Reg x) : A ≤ P.O :=
  fun _ h => P.reg_of_isIntegral le_rfl (ha.integral hx h)

theorem Chart.le_val (ha : Chart x A) {V : ValuationSubring F}
    (h : ∀ a : K, algebraMap K F a ∈ V) (hx : x ∈ V) : A.toSubring ≤ V.toSubring := by
  let S : Subalgebra K F := { V.toSubring with algebraMap_mem' := h }
  intro y hy
  have hy' : IsIntegral V y := ha.integral (S := S) hx hy
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy'
  exact z.property

private theorem int_transfer {S : Subalgebra K F} (hx : x ∈ S) {y}
    (hy : (aeval (R := K) x).toRingHom.IsIntegralElem y) :
    IsIntegral S y := by
  let f := (aeval (R := K) x).codRestrict S fun _ =>
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)) (aeval_mem_adjoin_singleton K x)
  exact RingHom.IsIntegralElem.of_comp (f := f.toRingHom) hy

private theorem rat_alg [IsCurve K F] (hx : Nonconstant K x)
    [Algebra K[X] F]
    (h : ∀ p : K[X], algebraMap K[X] F p = aeval x p) :
    ∃ _ : Algebra (RatFunc K) F,
      IsScalarTower K[X] (RatFunc K) F ∧ FunctionField K F ∧
      finrank (RatFunc K) F = finrank K⟮x⟯ F := by
  let e := RatFunc.algEquivOfTranscendental x hx.transcendental
  let f := K⟮x⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have he : finrank (RatFunc K) F = finrank K⟮x⟯ F :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) rfl
  have hfin : FunctionField K F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr hx.finite)
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  refine ⟨_, .of_algebraMap_eq ?_, hfin, he⟩
  intro p
  rw [h]
  change _ = K⟮x⟯.val (e (algebraMap _ _ p))
  unfold e
  rw [RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algHom_apply]
  rfl

theorem chart_full [IsCurve K F] (hx : Nonconstant K x) :
    ∃ (_ : Algebra K[X] F) (_ : Algebra (RatFunc K) F),
      IsScalarTower K[X] (RatFunc K) F ∧
      finrank (RatFunc K) F = finrank K⟮x⟯ F ∧
      ∃ (A : Subalgebra K F) (_ : Algebra K[X] A),
        IsDedekindDomain A ∧ IsFractionRing A F ∧ Algebra.FiniteType K A ∧ Chart x A ∧
        IsScalarTower K[X] A F ∧ IsScalarTower K K[X] A ∧ Module.Finite K[X] A ∧
        (algebraMap K[X] A X : F) = x := by
  let := (aeval (R := K) x).toRingHom.toAlgebra
  have : IsScalarTower K K[X] F :=
    .of_algebraMap_eq fun _ => ((aeval x).commutes _).symm
  obtain ⟨_, tw, hfin, he⟩ := rat_alg hx (fun _ => rfl)
  refine ⟨_, _, tw, he, ?_⟩
  let B := FunctionField.ringOfIntegers K F
  let A := B.restrictScalars K
  let alg := (inferInstance : Algebra K[X] B)
  let : Algebra K[X] A := alg
  have hb : Module.Finite K[X] B := IsIntegralClosure.finite K[X] (RatFunc K) F B
  have ht : Algebra.FiniteType K B := .trans (S := K[X]) inferInstance inferInstance
  have ex : (algebraMap K[X] A X : F) = x := aeval_X x
  have ha : Chart x A := by
    refine ⟨?_, FunctionField.ringOfIntegers.not_isField K F, fun hs _ hy => int_transfer hs hy⟩
    exact ex ▸ (algebraMap K[X] A X).property
  exact ⟨A, _, (inferInstance : IsDedekindDomain B), (inferInstance : IsFractionRing B F),
    ht, ha, (inferInstance : IsScalarTower K[X] B F), (inferInstance : IsScalarTower K K[X] B),
    hb, ex⟩

theorem chart [IsCurve K F] (hx : Nonconstant K x) :
    ∃ A : Subalgebra K F,
      IsDedekindDomain A ∧ IsFractionRing A F ∧ Algebra.FiniteType K A ∧ Chart x A := by
  obtain ⟨_, _, _, _, A, _, hd, hf, ht, ha, _⟩ := chart_full hx
  exact ⟨A, hd, hf, ht, ha⟩

end FunctionField

end BLFour
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/PrimeIdeals.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Places on an affine chart

Adic valuations at height-one primes give all places here; in fact
all proper valuation rings containing the chart. We can use some
maximal ideal above the center, and the fact that the associated
valuation ring is maximal among proper ones. Cf. also
`OAI/Computability/BorderVNP/BranchCurveDVR.lean` for related results.
-/

section
noncomputable section

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

namespace FunctionField

open IsDedekindDomain WithZero

variable {F : Type} [Field F] [Algebra K F]

section

variable {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]

def atPrime (m : HeightOneSpectrum A) : Place K F where
  ord x := -log (m.valuation F x)
  ord_zero := by simp
  ord_mul hx hy := by
    rw [map_mul, log_mul ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy), neg_add]
  min_ord_le {x y} h := by
    have le {a b : ℤᵐ⁰} (hne : a ≠ 0) (hab : a ≤ b) : - log b ≤ - log a :=
      neg_le_neg ((log_le_log hne (ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hab))).mpr hab)
    have hne := (map_ne_zero (m.valuation F)).mpr h
    rcases le_max_iff.mp ((m.valuation F).map_add x y) with h' | h'
    · exact min_le_of_left_le (le hne h')
    · exact min_le_of_right_le (le hne h')
  ord_algebraMap a := by
    by_cases ha : a = 0
    · simp [ha]
    have h : algebraMap K A a ∉ m.asIdeal :=
      m.asIdeal.notMem_of_isUnit ((isUnit_iff_ne_zero.mpr ha).map _)
    rw [IsScalarTower.algebraMap_apply K A F,
      m.valuation_eq_one_iff_notMem.mpr h, log_one, neg_zero]
  exists_ord_one := by
    obtain ⟨π, hπ⟩ := m.valuation_exists_uniformizer F
    exact ⟨π, by rw [hπ, log_exp, neg_neg]⟩

variable (m : HeightOneSpectrum A)

theorem ord_at (x : F) :
    (atPrime m).ord x = -log (m.valuation F x) := by rfl

theorem reg_at {x : F} : (atPrime m).Reg x ↔ m.valuation F x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Place.Reg, ord_at, neg_nonneg, ← log_one,
    log_le_log ((map_ne_zero _).mpr hx) one_ne_zero]

theorem van_at {x : F} : (atPrime m).Van x ↔ m.valuation F x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [(atPrime m).van_iff hx, ord_at, Left.neg_pos_iff, ← log_one,
    log_lt_log ((map_ne_zero _).mpr hx) one_ne_zero]

theorem reg_in (x : A) : (atPrime m).Reg (x : F) :=
  (reg_at m).mpr (m.valuation_le_one _)

theorem van_in (x : A) : (atPrime m).Van (x : F) ↔ x ∈ m.asIdeal :=
  (van_at m).trans (m.valuation_lt_one_iff_mem x)

theorem atPrime_inj {m n : HeightOneSpectrum A} (h : atPrime m = atPrime n) : m = n := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [← van_in, ← van_in, h]

theorem surj_val (nf : ¬ IsField A) (V : ValuationSubring F) (hne : V ≠ ⊤)
    (h : A.toSubring ≤ V.toSubring) :
    ∃ m : HeightOneSpectrum A, ∀ x, (atPrime m).Reg x ↔ x ∈ V := by
  let i : A →+* V := Subring.inclusion h
  let p := (IsLocalRing.maximalIdeal V).comap i
  obtain ⟨q, hq, hle⟩ := p.exists_le_maximal (Ideal.IsPrime.ne_top inferInstance)
  let n : HeightOneSpectrum A :=
    ⟨q, hq.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hq nf⟩
  suffices he : n.valuationSubringAtPrime F = V by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at he
    exact ⟨n, fun x => by rw [reg_at, ← he]; rfl⟩
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hne
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  intro x hx
  obtain ⟨z, d, hd⟩ := n.exists_primeCompl_mul_eq_of_integer x hx
  have hu : IsUnit (i d.val) := by
    by_contra hu
    exact d.property (hle (show d.val ∈ p from hu))
  have h1 : V.valuation (algebraMap A F d.val) = 1 := (V.valuation_eq_one_iff _).mp hu
  rw [← V.valuation_le_one_iff, ← mul_one (V.valuation x), ← h1, ← map_mul, hd, h1]
  exact (V.valuation_le_one_iff _).mpr (h z.property)

theorem Chart.surj {x : F} (ha : Chart x A) {P : Place K F} (hx : P.Reg x) :
    ∃ m : HeightOneSpectrum A, atPrime m = P := by
  obtain ⟨m, hm⟩ := surj_val ha.not_field P.valSub P.valSub_ne_top (ha.le_O hx)
  exact ⟨m, Place.ext_of_reg_imp fun z => (hm z).mp⟩

theorem Chart.mem_of_reg {x : F} (ha : Chart x A) {y : F}
    (hy : ∀ P : Place K F, P.Reg x → P.Reg y) : y ∈ A := by
  obtain ⟨z, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F y
    (fun n : HeightOneSpectrum A => (reg_at n).mp (hy _ (reg_in n ⟨x, ha.mem⟩)))
  exact z.property

end

-- Nullstellensatz pattern, cf. Transcendence/Curves/Patching.lean.
open scoped RingTheory

theorem constants_surj {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (m : Ideal A) [m.IsMaximal] :
    Function.Surjective (algebraMap K (A ⧸ m)) := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2

private theorem sub_mem {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (m : Ideal A) [m.IsMaximal] (x : A) : ∃ a : K, x - algebraMap K A a ∈ m := by
  obtain ⟨a, ha⟩ := constants_surj (K := K) m (Ideal.Quotient.mk m x)
  exact ⟨a, by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact ha.symm⟩

theorem placeTheory : PlaceTheory K where
  residue {F} _ _ _ P x hx := by
    by_cases hn : Nonconstant K x
    · obtain ⟨A, _, _, _, ha⟩ := chart hn
      obtain ⟨m, rfl⟩ := ha.surj hx
      obtain ⟨a, h⟩ := sub_mem (K := K) m.asIdeal ⟨x, ha.mem⟩
      exact ⟨a, (van_in m _).mpr h⟩
    · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hn
      exact ⟨a, by simp⟩
  place_of_not_top {F} _ _ _ V hne h := by
    obtain ⟨x, hn, hx⟩ : ∃ x : F, Nonconstant K x ∧ x ∈ V := by
      obtain ⟨y, hy⟩ := exists_nonconstant (K := K) F
      rcases V.mem_or_inv_mem y with h | h
      · exact ⟨_, hy, h⟩
      · exact ⟨_, hy.inv, h⟩
    obtain ⟨A, _, _, _, ha⟩ := chart hn
    obtain ⟨m, hm⟩ := surj_val ha.not_field V hne (ha.le_val h hx)
    exact ⟨_, hm⟩

section
variable [IsCurve K F]
  {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
  {x : F}

local instance : PlaceTheory K := placeTheory

theorem res_zero (m : HeightOneSpectrum A) (y : A) :
    (atPrime m).res y = 0 ↔ y ∈ m.asIdeal := by
  rw [(atPrime m).res_eq_zero_iff (reg_in m y), van_in]

theorem Chart.inj (ha : Chart x A) {P Q : Place K F} (hp : P.Reg x) (hq : Q.Reg x)
    (h : ∀ y : A, P.res y = Q.res y) : P = Q := by
  obtain ⟨m, rfl⟩ := ha.surj hp
  obtain ⟨n, rfl⟩ := ha.surj hq
  refine congrArg _ (HeightOneSpectrum.ext (Ideal.ext fun y => ?_))
  rw [← res_zero, ← res_zero, h]

omit [IsCurve K F] in
theorem Chart.of_hom (ha : Chart x A) (f : A →ₐ[K] K) :
    ∃ P : Place K F, P.Reg x ∧ ∀ y : A, P.res y = f y := by
  have hm : (RingHom.ker f).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective f (fun a => ⟨algebraMap K A a, by simp⟩)
  let m : HeightOneSpectrum A :=
    ⟨_, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm ha.not_field⟩
  refine ⟨atPrime m, reg_in m ⟨x, ha.mem⟩, fun y => ?_⟩
  apply (atPrime m).res_eq_of_van_sub
  apply (van_in m (y - algebraMap K A (f y))).mpr
  change f _ = 0
  simp

theorem separate (P Q : Place K F) (hne : P ≠ Q) {t : F} (ht : Nonconstant K t)
    (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x := by
  by_contra! h
  obtain ⟨B, _, _, _, hb⟩ := chart ht
  have hmem : t ∈ Algebra.adjoin K {t} := Algebra.subset_adjoin (Set.mem_singleton _)
  exact hne (hb.inj hp hq (fun y => h y (hb.integral hmem y.property)))

theorem local_num (P : Place K F) {S : Subalgebra K F} {t : F}
    (ht : t ∈ S) (hn : Nonconstant K t) (hp : S ≤ P.O) (hx : P.Reg x) :
    ∃ y : F, IsIntegral S y ∧ P.res y ≠ 0 ∧ IsIntegral S (x * y) := by
  obtain ⟨B, _, _, _, hb⟩ := chart hn
  obtain ⟨m, rfl⟩ := hb.surj (hp ht)
  obtain ⟨z, d, e⟩ := m.exists_primeCompl_mul_eq_of_integer x ((reg_at m).mp hx)
  refine ⟨algebraMap B F d.val, hb.integral ht d.val.property,
    fun h => d.property ((res_zero m d.val).mp h), ?_⟩
  rw [e]
  exact hb.integral ht z.property

end

end FunctionField

end BLFour
end
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/Zeros.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Sum of orders at zeros

Use the fundamental identity for Dedekind domains (ramification and
inertia). Via inversion this gives finiteness for principal divisors
and degree of poles.
-/

noncomputable section

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

namespace FunctionField

open Polynomial IsDedekindDomain Module
open scoped RingTheory IntermediateField

private theorem inertia_one {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra.FiniteType K S] (p : Ideal R) (m : Ideal S)
    [p.IsMaximal] [m.IsMaximal] [m.LiesOver p] :
    m.inertiaDeg R = 1 := by
  let := Ideal.Quotient.field p
  rw [Ideal.inertiaDeg_eq_of_isMaximal p m, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  refine ⟨(algebraMap (R ⧸ p) (S ⧸ m)).injective, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := constants_surj (K := K) m y
  exact ⟨algebraMap K _ a, (IsScalarTower.algebraMap_apply K (R ⧸ p) (S ⧸ m) a).symm⟩

variable {F : Type} [Field F] [Algebra K F]

private theorem ord_eq_e {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    {R : Type} [CommRing R] [Algebra R A] (m : HeightOneSpectrum A)
    (r : R) (hr : algebraMap R A r ≠ 0) :
    (atPrime m).ord (algebraMap A F (algebraMap R A r)) =
    (Ideal.span {r}).ramificationIdx' m.asIdeal := by
  have h : (Ideal.span {r}).map (algebraMap R A) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, Ne, Ideal.span_singleton_eq_bot]
    exact hr
  rw [ord_at, m.valuation_of_algebraMap, m.intValuation_eq_exp_neg_multiplicity hr,
    WithZero.log_exp, neg_neg,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity h m.isPrime,
    Ideal.map_span, Set.image_singleton]

private theorem zeros [IsCurve K F] {x : F} (hx : Nonconstant K x) :
    ∃ s : Finset (Place K F), (∀ P, P ∈ s ↔ 0 < P.ord x) ∧
      ∑ P ∈ s, P.ord x = finrank K⟮x⟯ F := by
  obtain ⟨_, _, _, hr, A, _, _, _, _, ha, _, _, _, hxA⟩ := chart_full hx
  have := FaithfulSMul.of_field_isFractionRing K[X] A (RatFunc K) F
  let p : Ideal K[X] := Ideal.span {X}
  have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp X_ne_zero
  have : p.IsMaximal :=
    ((Ideal.span_singleton_prime X_ne_zero).mpr prime_X).isMaximal hp
  have lies (m : HeightOneSpectrum A) : m.asIdeal.LiesOver p ↔ 0 < (atPrime m).ord x := by
    rw [← (atPrime m).van_iff hx.ne_zero, ← hxA, van_in]
    exact Ideal.liesOver_span_iff m.isPrime.ne_top prime_X
  let t := p.primesOver A
  let : Fintype t := (Algebra.QuasiFinite.finite_primesOver (S := A) p).fintype
  have iff_mem (q : Ideal A) : q ∈ t ↔ q.IsPrime ∧ q.LiesOver p := Iff.rfl
  let prime (q : t) : HeightOneSpectrum A :=
    have := ((iff_mem _).mp q.property).2
    ⟨q.val, ((iff_mem _).mp q.property).1, Ideal.ne_bot_of_liesOver_of_ne_bot hp _⟩
  let f : t ↪ Place K F :=
    ⟨fun q => atPrime (prime q), fun _ _ e =>
      Subtype.ext (congrArg HeightOneSpectrum.asIdeal (atPrime_inj e))⟩
  refine ⟨Finset.univ.map f, fun P => ?_, ?_⟩
  · rw [Finset.mem_map]
    constructor
    · rintro ⟨q, -, rfl⟩
      exact (lies (prime q)).mp (((iff_mem _).mp q.property).2)
    · intro hP
      obtain ⟨m, rfl⟩ := ha.surj hP.le
      exact ⟨⟨_, (iff_mem _).mpr ⟨m.isPrime, (lies m).mpr hP⟩⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map, ← hr, IsFractionRing.finrank_eq K[X] (RatFunc K) A F,
      ← Ideal.sum_ramification_inertia_eq_finrank p A, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    let m := prime q
    change (atPrime m).ord x = (↑(m.asIdeal.ramificationIdx K[X] * m.asIdeal.inertiaDeg K[X]) : ℤ)
    have : m.asIdeal.LiesOver p := ((iff_mem _).mp q.property).2
    have := HeightOneSpectrum.isMaximal m
    rw [inertia_one (K := K) p m.asIdeal, mul_one, ← Ideal.ramificationIdx'_eq_ramificationIdx p m.asIdeal hp,
      ← hxA]
    exact ord_eq_e m X (fun e => hx.ne_zero (by rw [← hxA, e]; rfl))

private theorem support : FinitenessOfSupport K where
  toPlaceTheory := placeTheory
  finite {F} _ _ _ x := by
    by_cases hx : Nonconstant K x
    · obtain ⟨s, hs, -⟩ := zeros hx
      obtain ⟨t, ht, -⟩ := zeros hx.inv
      refine (s.finite_toSet.union t.finite_toSet).subset (fun P (h : P.ord x ≠ 0) => ?_)
      change P ∈ s ∨ P ∈ t
      rw [hs, ht, P.ord_inv]
      omega
    obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    simp

local instance : FinitenessOfSupport K := support

open IntermediateField

theorem divisorTheory : DivisorTheory K where
  toFinitenessOfSupport := support
  fdeg_eq {F} _ _ _ x hx := by
    -- Adjoin equality as in FunctionField/Degree.
    have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
      adjoin_simple_le_iff.mpr (K⟮z⟯.inv_mem (mem_adjoin_simple_self K z))
    have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    obtain ⟨s, hs, h⟩ := zeros hx.inv
    have heq : (poles K x).support = s := by
      ext P
      rw [hs, Finsupp.mem_support_iff, Ne, poles_apply_eq_zero, Place.Reg, P.ord_inv]
      omega
    rw [← Int.ofNat_inj, ← deg_poles, deg_apply, heq, ← he, ← h]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [hs, P.ord_inv, neg_pos] at hP
    rw [poles_apply_of_neg hP, P.ord_inv]
  separate := separate

end FunctionField

end BLFour
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/WeakRiemannRoch.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Weak Riemann-Roch

The deficiency is bounded on a sequence of divisors with dimensions
going to infinity (use a field basis and powers of a parameter).
Thus it is bounded everywhere by monotonicity also under adding
divisors with a section. This gives the genus; then every sufficiently
high degree divisor attains this maximum deficiency.
-/

noncomputable section

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

namespace FunctionField

open IntermediateField Module

variable {F : Type} [Field F] [Algebra K F]

private theorem lin_pow {x : F} (hx : Nonconstant K x) :
    LinearIndependent K (fun n : ℕ => x ^ n) := by
  have := (Polynomial.basisMonomials K).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx.transcendental))
  simpa [Function.comp_def, Polynomial.coe_basisMonomials] using this

variable [DivisorTheory K] [IsCurve K F]

private theorem sequence {x : F} (hx : Nonconstant K x) :
    ∃ D : Divisor K F, ∀ n : ℕ, n * fdeg K x ≤ ell (n • poles K x + D) := by
  have := hx.finite
  let d := finrank K⟮x⟯ F
  let b : Basis (Fin d) K⟮x⟯ F := finBasis K⟮x⟯ F
  let D := ∑ j, poles K (b j)
  refine ⟨D, fun n => ?_⟩
  let y : K⟮x⟯ := ⟨x, mem_adjoin_simple_self K x⟩
  have hy : Nonconstant K y := (nonconstant_map_iff K⟮x⟯.val).mp hx
  let v (i : Fin n) := y ^ (i : ℕ)
  have hv : LinearIndependent K v := (lin_pow hy).comp _ Fin.val_injective
  let S := space (n • poles K x + D)
  have mem (i : Fin n) (j : Fin d) : v i • b j ∈ S := by
    unfold S
    rw [Algebra.smul_def]
    unfold v
    rw [map_pow]
    apply mul_mem_space
    · change x ^ (i : ℕ) ∈ space (n • poles K x)
      rw [mem_space_poles (nsmul_nonneg (poles_nonneg _) _), poles_pow]
      exact nsmul_le_nsmul_left (poles_nonneg _) i.isLt.le
    · have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => poles_nonneg _
      rw [mem_space_poles hD]
      exact Finset.single_le_sum (fun k _ => poles_nonneg (b k)) (Finset.mem_univ j)
  let w (ij : Fin n × Fin d) : S := ⟨_, mem ij.1 ij.2⟩
  have hw : LinearIndependent K w :=
    .of_comp S.subtype (linearIndependent_smul hv b.linearIndependent)
  rw [hx.fdeg_eq]
  simpa only [Fintype.card_prod, d, S, ell, Fintype.card_fin] using hw.fintype_card_le_finrank

private def defect (D : Divisor K F) : ℤ := deg D + 1 - ell D

private theorem mono : Monotone (defect (K := K) (F := F)) := by
  intro D E h
  have := deficiency_mono h
  unfold defect
  omega

private theorem defect_le {D E : Divisor K F} (h : 0 < ell (E - D)) :
    defect D ≤ defect E := by
  obtain ⟨x, -, hx⟩ := ell_pos_iff_effective.mp h
  rw [← add_sub_assoc, sub_nonneg] at hx
  simpa [defect, ell_divs_add] using mono hx

variable (F)

private theorem bounded : ∃ c : ℤ, ∀ D : Divisor K F, defect D ≤ c := by
  obtain ⟨x, hx⟩ := exists_nonconstant (K := K) F
  obtain ⟨G, hG⟩ := sequence hx
  refine ⟨deg G + 1, fun D => (mono (show D ≤ D ⊔ 0 from le_sup_left)).trans ?_⟩
  let H := D ⊔ 0
  obtain ⟨n, hn⟩ := exists_nat_gt (deg H)
  let E := n • poles K x + G
  have hE : (n : ℤ) * fdeg K x ≤ (ell E : ℤ) := by exact_mod_cast hG n
  have hEH : 0 < ell (E - H) := by
    have := deficiency_mono (sub_le_self E (show 0 ≤ H from le_sup_right))
    rw [map_sub] at this
    have : (n : ℤ) ≤ n * (fdeg K x : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ hx.fdeg_pos
    omega
  refine (defect_le hEH).trans ?_
  have : deg E = (n : ℤ) * fdeg K x + deg G := by
    rw [show E = _ + _ from rfl, map_add, map_nsmul, deg_poles, nsmul_eq_mul]
  unfold defect
  omega

private theorem attained : (∃ D : Divisor K F, defect D = genus K F) ∧
    (∀ D : Divisor K F, defect D ≤ genus K F) := by
  obtain ⟨c, hc⟩ := bounded (K := K) F
  obtain ⟨_, ⟨D, rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : Divisor K F, defect E = z)
    ⟨c, by rintro _ ⟨E, rfl⟩; exact hc E⟩ ⟨_, 0, rfl⟩
  have max (E : Divisor K F) := hm _ ⟨E, rfl⟩
  have h (E : Divisor K F) := Int.toNat_le_toNat (max E)
  have hg : genus K F = (defect D).toNat := by
    change (⨆ E : Divisor K F, (defect E).toNat) = _
    exact le_antisymm (ciSup_le h)
      (le_ciSup ⟨_, by rintro _ ⟨E, rfl⟩; exact h E⟩ D)
  have h0 : 0 ≤ defect D := by simpa [defect] using max 0
  rw [hg, Int.toNat_of_nonneg h0]
  exact ⟨⟨D, rfl⟩, max⟩

private theorem highDegree :
    ∃ n : ℤ, ∀ E : Divisor K F, n ≤ deg E →
      (ell E : ℤ) = deg E + 1 - genus K F := by
  obtain ⟨⟨D, hD⟩, max⟩ := attained (K := K) F
  refine ⟨genus K F + deg D, fun E hE => ?_⟩
  have h : 0 < ell (E - D) := by
    have := max (E - D)
    rw [defect, map_sub] at this
    omega
  have he := le_antisymm (max E) (hD.ge.trans (defect_le h))
  unfold defect at he
  omega

theorem weakRR : RiemannRochBounds K where
  toDivisorTheory := inferInstance
  rr_lower {L} _ _ _ D := by
    have := (attained (K := K) L).2 D
    unfold defect at this
    omega
  rr_high L _ _ _ := highDegree L

end FunctionField

end BLFour
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/Hurwitz.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


noncomputable section

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

namespace FunctionField

open Module Filter

variable {F : Type} [Field F] [Algebra K F] {x : F}

private theorem space_inf (D E : Divisor K F) :
    space (D ⊓ E) = space D ⊓ space E := by
  refine le_antisymm (le_inf (space_mono inf_le_left) (space_mono inf_le_right))
    (fun z ⟨h, h'⟩ => ?_)
  by_cases hz : z = 0
  · simp [hz]
  refine (mem_space hz).mpr (fun P => ?_)
  rw [Finsupp.inf_apply]
  have := (mem_space hz).mp h P
  have := (mem_space hz).mp h' P
  omega

variable [IsCurve K F] [RiemannRochBounds K]

private theorem space_sup_high (F : Type) [Field F] [Algebra K F] [IsCurve K F] :
    ∃ n : ℤ, ∀ D E : Divisor K F, n ≤ deg (D ⊓ E) →
      space D ⊔ space E = space (D ⊔ E) := by
  obtain ⟨n, h⟩ := rr_high (K := K) F
  unfold ell at h
  refine ⟨n, fun D E hn =>
    Submodule.eq_of_le_of_finrank_eq
      (sup_le (space_mono le_sup_left) (space_mono le_sup_right)) ?_⟩
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (space D) (space E)
  rw [← space_inf] at eq
  have hd := congrArg deg (inf_add_sup D E)
  rw [map_add, map_add] at hd
  have := h _ hn
  have := h D (hn.trans (deg_mono inf_le_left))
  have := h E (hn.trans (deg_mono inf_le_right))
  have := h (D ⊔ E) (hn.trans (deg_mono (le_trans inf_le_left le_sup_left)))
  omega

private theorem high (hx : Nonconstant K x) (n : ℤ) :
    ∀ᶠ d : ℕ in atTop, n ≤ deg (d • poles K x) := by
  filter_upwards [eventually_ge_atTop n.toNat] with d hd
  rw [map_nsmul, deg_poles, nsmul_eq_mul]
  exact le_trans (show n ≤ (d : ℤ) by omega)
    (by exact_mod_cast Nat.le_mul_of_pos_right d hx.fdeg_pos)

private theorem generate (hx : Nonconstant K x) :
    ∀ᶠ d : ℕ in atTop, ∀ w ∈ space ((d + 1) • poles K x),
      ∃ y ∈ space (d • poles K x), ∃ z ∈ space (d • poles K x), w = y + x * z := by
  let E := divs K x⁻¹
  obtain ⟨n, h⟩ := space_sup_high (K := K) F
  filter_upwards [high hx (n - deg (0 ⊓ E))] with d hd w hw
  let D := d • poles K x
  have hi : D ⊓ (E + D) = (0 ⊓ E) + D := by rw [inf_add, zero_add]
  have hs : D ⊔ (E + D) = (d + 1) • poles K x := by
    rw [add_comm d, add_smul, one_smul]
    change _ = (-divs K x ⊔ 0) + D
    rw [sup_add, zero_add, sup_comm D, ← divs_inv]
  have hn : n ≤ deg (D ⊓ (E + D)) := by
    rw [hi, map_add, ← sub_le_iff_le_add']
    exact hd
  rw [← hs, ← h _ _ hn] at hw
  obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
  exact ⟨y, hy, u * x⁻¹, (mem_space_divs_add (inv_ne_zero hx.ne_zero)).mp hu,
    by rw [mul_left_comm x, mul_inv_cancel₀ hx.ne_zero, mul_one]⟩

section Chart

open Polynomial

omit [RiemannRochBounds K] in
private theorem slim {A : Type} [CommRing A] [IsDedekindDomain A] (nf : ¬ IsField A) :
    BLFour.External.NumberTheory.ABC.Curve.Hurwitz.HasCyclicCotangentSpaces A := by
  intro m hm
  have h : m ^ 2 ≠ 0 := pow_ne_zero _ (Ring.ne_bot_of_isMaximal_of_not_isField hm nf)
  obtain ⟨z, hz⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.pow_le_self (by decide)) h
  refine ⟨z, ?_, by rw [sup_comm, hz]⟩
  rw [← hz]
  exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))

private def filtration (A : Subalgebra K F) (x : F) (d : ℕ) : Submodule K A :=
  (space (d • poles K x)).comap A.toSubmodule.subtype

variable {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]

private theorem space_le (ha : Chart x A) (d : ℕ) :
    space (d • poles K x) ≤ A.toSubmodule := by
  intro y hy
  rw [mem_space_poles (nsmul_nonneg (poles_nonneg _) _)] at hy
  apply ha.mem_of_reg
  intro P hp
  rw [← poles_apply_eq_zero]
  exact le_antisymm ((hy P).trans (by simp [poles_apply_eq_zero.mpr hp])) (poles_nonneg y P)

private def filtrationEquiv (ha : Chart x A) (d : ℕ) :
    filtration A x d ≃ₗ[K] space (d • poles K x) :=
  Submodule.comapSubtypeEquivOfLe (space_le ha d)

private theorem good (hx : Nonconstant K x) (ha : Chart x A) [Algebra K[X] A]
    (ht : (BLFour.External.NumberTheory.ABC.Curve.Hurwitz.parameter K A : F) = x) :
    BLFour.External.NumberTheory.ABC.Curve.Hurwitz.DegreeFiltration (filtration A x) (fdeg K x) (genus K F) where
  positive := hx.fdeg_pos
  mono := fun _ _ hij => Submodule.comap_mono
    (space_mono (nsmul_le_nsmul_left (poles_nonneg _) hij))
  finite d := Module.Finite.equiv (filtrationEquiv ha d).symm
  exhaustive y := by
    let z : F := y
    refine ⟨fdeg K z, (mem_space_poles (nsmul_nonneg (poles_nonneg _) _)).mpr ?_⟩
    change poles K z ≤ _
    intro P
    rw [Finsupp.smul_apply]
    rcases (show (0 : ℤ) ≤ poles K x P from poles_nonneg x P).eq_or_lt with h | h
    · have hp : P.Reg z := ha.le_O (poles_apply_eq_zero.mp h.symm) y.property
      rw [← h, smul_zero, poles_apply_eq_zero.mpr hp]
    · refine (coeff_le_deg (poles_nonneg z) P).trans ?_
      rw [deg_poles, nsmul_eq_mul]
      exact le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
  one := one_mem_space.mpr (nsmul_nonneg (poles_nonneg _) _)
  mul {y z i j} hy hz := by
    change (y : F) * z ∈ space _
    rw [add_smul]
    exact mul_mem_space hy hz
  variable_mem := by
    change (BLFour.External.NumberTheory.ABC.Curve.Hurwitz.parameter K A : F) ∈ space _
    rw [ht, one_smul, mem_space_poles (poles_nonneg _)]
  hilbert := by
    obtain ⟨n, h⟩ := rr_high (K := K) F
    filter_upwards [high hx n] with d hd
    have he := h _ hd
    rw [map_nsmul, deg_poles, nsmul_eq_mul, mul_comm, ← Nat.cast_mul, ell] at he
    rw [(filtrationEquiv ha d).finrank_eq]
    omega
  generation := by
    filter_upwards [generate hx] with d hd w hw
    obtain ⟨y, hy, z, hz, e⟩ := hd w hw
    refine ⟨⟨y, space_le ha d hy⟩, hy, ⟨z, space_le ha d hz⟩, hz, Subtype.ext ?_⟩
    change (w : F) = y + (_ : F) * z
    rwa [ht]

omit [IsDedekindDomain A] [IsFractionRing A F] in
private theorem reduced (hx : Nonconstant K x)
    (full : (fiber (K := K) x none).ncard = fdeg K x) :
    BLFour.External.NumberTheory.ABC.Curve.Hurwitz.ReducedTop (filtration A x) (fdeg K x) := by
  refine Eventually.of_forall (fun d y _ hpow => ?_)
  let n := fdeg K x
  have hn : 0 < n := hx.fdeg_pos
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  change (y : F) ^ n ∈ space (((d + 1) * n - 1) • poles K x) at hpow
  rw [mem_space_poles (nsmul_nonneg (poles_nonneg _) _), poles_pow] at hpow
  refine (mem_space_poles (nsmul_nonneg (poles_nonneg _) _)).mpr ?_
  change poles K (y : F) ≤ _
  intro P
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  have hlo : (0 : ℤ) ≤ poles K x P := poles_nonneg x P
  have hhi : poles K x P ≤ 1 := (hx.ncard_fiber_eq_iff none).mp full P
  have h := hpow P
  rw [Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at h
  rcases (show poles K x P = 0 ∨ poles K x P = 1 by omega) with e | e
  · rw [e, mul_zero] at h ⊢
    exact nonpos_of_mul_nonpos_right h hn'
  · rw [e, mul_one] at h ⊢
    have hlt : (n : ℤ) * poles K (y : F) P < (n : ℤ) * (d + 1) := by
      apply h.trans_lt
      rw [mul_comm (n : ℤ), ← Nat.cast_succ, ← Nat.cast_mul, Nat.cast_lt]
      exact Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) hn) (by decide)
    exact Int.lt_add_one_iff.mp ((mul_lt_mul_iff_right₀ hn').mp hlt)

private theorem fibers (ha : Chart x A) [Algebra K[X] A]
    (ht : (BLFour.External.NumberTheory.ABC.Curve.Hurwitz.parameter K A : F) = x) (a : K) :
    (BLFour.External.NumberTheory.ABC.Curve.Hurwitz.fiber A a).ncard = (fiber x (some a)).ncard := by
  have reg (p : fiber x (some a)) : p.1.Reg x :=
    (p.1.value_eq_some_iff.mp p.property).1
  let g (p : fiber x (some a)) : BLFour.External.NumberTheory.ABC.Curve.Hurwitz.fiber A a :=
    ⟨p.1.resHom.comp (Subalgebra.inclusion (ha.le_O (reg p))), by
      change p.1.res (BLFour.External.NumberTheory.ABC.Curve.Hurwitz.parameter K A) = a
      rw [ht]
      exact (p.1.value_eq_some_iff.mp p.property).2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro p q e
      exact Subtype.ext (ha.inj (reg p) (reg q) (fun y =>
        congrArg (fun f : BLFour.External.NumberTheory.ABC.Curve.Hurwitz.fiber A a => f.val y) e))
    rintro ⟨f, hf⟩
    obtain ⟨P, hp, he⟩ := ha.of_hom f
    have hm : P.value x = some a := by
      refine P.value_eq_some_iff.mpr ⟨hp, ?_⟩
      rw [← ht, he]
      exact hf
    exact ⟨⟨P, hm⟩, Subtype.ext (AlgHom.ext he)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm

end Chart

private theorem affine_hurwitz (hx : Nonconstant K x) :
    (∀ᶠ a : K in cofinite, (fiber x (some a)).ncard = fdeg K x) ∧
    ((fiber (K := K) x none).ncard = fdeg K x →
      ∃ s : Finset K, 2 * (fdeg K x : ℤ) + 2 * (genus K F : ℤ) - 2 ≤
        ∑ a ∈ s, ((fdeg K x : ℤ) - ((fiber x (some a)).ncard : ℤ))) := by
  obtain ⟨_, _, _, _, A, _, _, _, _, ha, _, _, _, ht⟩ := chart_full hx
  obtain ⟨sizes, bound⟩ := BLFour.External.NumberTheory.ABC.Curve.Hurwitz.affine_hurwitz_bound (slim ha.not_field) (good hx ha ht)
  constructor
  · simpa only [fibers ha ht] using sizes.generic
  intro full
  obtain ⟨s, hs⟩ := bound (reduced hx full)
  simp only [fibers ha ht] at hs
  have h2 : 2 ≤ 2 * fdeg K x + 2 * genus K F := by have := hx.fdeg_pos; omega
  have hi := Int.ofNat_le.mpr hs
  rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sum] at hi
  exact ⟨s, hi.trans (Finset.sum_le_sum (fun a _ => (Nat.cast_sub (hx.ncard_fiber_le (some a))).le))⟩

/-! Moving infinity -/

private theorem eq_inv_value {P Q : Place K F} (hx : x ≠ 0) (h : P.value x = Q.value x) :
    P.value x⁻¹ = Q.value x⁻¹ := by
  classical
  have hr (p : Place K F) : p.res x = (p.value x).getD 0 := by
    by_cases hp : 0 ≤ p.ord x
    · rw [p.value_eq_some hp]; rfl
    rw [p.res_eq_zero_of_not_reg hp, p.value_eq_none_iff.mpr (not_le.mp hp)]
    rfl
  have hn (p : Place K F) : 0 ≤ p.ord x⁻¹ ↔ p.value x ≠ some 0 := by
    rw [p.ord_inv, neg_nonneg, Ne, p.value_eq_iff_van, map_zero, sub_zero, p.van_iff hx, not_lt]
  simp only [Place.value] -- at inverse
  rw [P.res_inv, Q.res_inv, hr P, hr Q]
  simp only [hn P, hn Q, h]

private theorem eq_move {P Q : Place K F} (hx : Nonconstant K x)
    (h : P.value x = Q.value x) (a : K) :
    P.value (x - algebraMap K F a)⁻¹ = Q.value (x - algebraMap K F a)⁻¹ := by
  apply eq_inv_value (hx.sub_algebraMap a).ne_zero
  open Polynomial in
    have e : 0 < (X - C a).natDegree := by simp
    have hp := P.value_aeval x e
    have hq := Q.value_aeval x e
    rw [map_sub, aeval_X, aeval_C] at hp hq
    rw [hp, hq, h]

private theorem hurwitz (hx : Nonconstant K x) :
    ∃ s : Finset (Option K),
      2 * (fdeg K x : ℤ) + 2 * (genus K F : ℤ) - 2 ≤
        ∑ a ∈ s, ((fdeg K x : ℤ) - ((fiber x a).ncard : ℤ)) := by
  obtain ⟨a, ha⟩ := (affine_hurwitz hx).1.exists
  let y := (x - algebraMap K F a)⁻¹
  have hy : Nonconstant K y := (hx.sub_algebraMap a).inv
  have hd : fdeg K y = fdeg K x := by
    unfold y
    rw [fdeg_inv, fdeg, poles_sub_C]
    rfl
  have full : (fiber (K := K) y none).ncard = fdeg K y := by
    rw [← hy.fiberDiv_support, hd, ← ha, ← hx.fiberDiv_support]
    rfl
  obtain ⟨s, hs⟩ := (affine_hurwitz hy).2 full
  rw [hd] at hs
  -- Each y-fiber contains an x-fiber; choose one.
  choose p hp using fun b : K => hy.exists_value (some b)
  let f : K ↪ Option K := ⟨fun b => (p b).value x, fun b c e => by
    have : (p b).value y = (p c).value y := eq_move hx e a
    rw [hp, hp] at this
    exact Option.some.inj this⟩
  refine ⟨s.map f, hs.trans ?_⟩
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [sub_le_sub_iff_left, Int.ofNat_le]
  have sub : fiber x (f b) ⊆ fiber y (some b) :=
    fun P h => (show P.value y = (p b).value y from eq_move hx h a).trans (hp b)
  exact Set.ncard_le_ncard sub (hy.finite_fiber _)

theorem finish : FunctionFieldTheory K where
  toRiemannRochBounds := inferInstance
  generic_fiber hx := (affine_hurwitz hx).1
  hurwitz hx := hurwitz hx

end FunctionField

end BLFour
end
end

section
/-
Adapted from OpenAI, openai/math (Apache-2.0), 0a7d702ba75db81ba09de7600adeefcd637588c1.
Source: lean/OAI/NumberTheory/Vojta/Unbounded/Four/FunctionField/DivisorTheory.lean
Modified for version 4.36 and the BLFour namespace. Function-field modules
use an arbitrary algebraically closed characteristic-zero base field.
See LICENSE and the BLFour-port archive for provenance and transformations.
-/


/-!
# Curve function field theory

Discharge the function-field inputs: places, degrees, weak
Riemann-Roch and a Hurwitz bound.
-/

noncomputable section

namespace BLFour


variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

variable (K)

theorem functionFieldTheory : FunctionFieldTheory K :=
  by
    let : DivisorTheory K := FunctionField.divisorTheory
    let : RiemannRochBounds K := FunctionField.weakRR
    exact FunctionField.finish

variable {K}

variable {F : Type} [Field F] [Algebra K F] [IsCurve K F]

/-- On the normalization in F of the chart the local ring at
the induced point contains every function regular at the place. -/
theorem Place.local_num (p : Place K F) {A : Subalgebra K F} {t : F}
    (ht : t ∈ A) (hn : Nonconstant K t) (hp : A ≤ p.O) {x : F} (hx : p.Reg x) :
    ∃ y : F, IsIntegral A y ∧ p.res y ≠ 0 ∧ IsIntegral A (x * y) :=
  FunctionField.local_num p ht hn hp hx

end BLFour
end
end
