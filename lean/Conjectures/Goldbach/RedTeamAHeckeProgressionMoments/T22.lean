import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T21

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
section
section
noncomputable section
open scoped WithZero
open IsDedekindDomain Polynomial
namespace TauCeti
namespace Place
variable (k : Type*) [Field k]
def infty : Place k (RatFunc k) :=
  letI := Classical.decEq (RatFunc k)
  { valuation := RatFunc.inftyValuation k
    valuation_surjective := by
      intro γ
      rcases eq_or_ne γ 0 with rfl | hγ
      · exact ⟨0, map_zero _⟩
      · exact ⟨RatFunc.X ^ (WithZero.log γ), by
          rw [RatFunc.inftyValuation.X_zpow, WithZero.exp_log hγ]⟩
    isTrivialOn := inferInstance }
theorem valuation_infty [inst : DecidableEq (RatFunc k)] :
    (infty k).valuation = RatFunc.inftyValuation k := by
  cases Subsingleton.elim inst (Classical.decEq (RatFunc k))
  exact (rfl)
variable {k}
theorem valuation_infty_apply {f : RatFunc k} (hf : f ≠ 0) :
    (infty k).valuation f = WithZero.exp f.intDegree := by
  classical
  rw [valuation_infty, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_ne_zero (F := k) hf]
@[simp]
theorem ord_infty (f : RatFunc k) : (infty k).ord f = -f.intDegree := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [Place.ord_def, valuation_infty_apply hf, WithZero.log_exp]
theorem isUniformizer_infty : (infty k).valuation.IsUniformizer (RatFunc.X : RatFunc k)⁻¹ := by
  rw [isUniformizer_iff_ord_eq_one, ord_inv, ord_infty, RatFunc.intDegree_X, neg_neg]
theorem ord_infty_inv_X : (infty k).ord (RatFunc.X : RatFunc k)⁻¹ = 1 := by
  rw [ord_inv, ord_infty, RatFunc.intDegree_X, neg_neg]
theorem valuation_infty_lt_one_iff {f : RatFunc k} (hf : f ≠ 0) :
    (infty k).valuation f < 1 ↔ f.intDegree < 0 := by
  rw [valuation_infty_apply hf, ← WithZero.exp_zero, WithZero.exp_lt_exp]
theorem valuation_infty_sub_leadingCoeff_div_lt_one {x : RatFunc k} (hx0 : x ≠ 0)
    (hx : x.intDegree = 0) :
    (infty k).valuation
        (x - algebraMap k (RatFunc k) (x.num.leadingCoeff / x.denom.leadingCoeff)) < 1 := by
  set P := x.num with hP
  set Q := x.denom with hQ
  have hP0 : P ≠ 0 := RatFunc.num_ne_zero hx0
  have hQ0 : Q ≠ 0 := x.denom_ne_zero
  have hQF : algebraMap k[X] (RatFunc k) Q ≠ 0 := by simpa using hQ0
  have hnum : algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q = x :=
    RatFunc.num_div_denom x
  have hdeg : P.natDegree = Q.natDegree := by
    have h := hx
    simp only [RatFunc.intDegree, ← hP, ← hQ] at h
    omega
  set c : k := P.leadingCoeff / Q.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hP0) (leadingCoeff_ne_zero.2 hQ0)
  have hcC : algebraMap k (RatFunc k) c = algebraMap k[X] (RatFunc k) (Polynomial.C c) := by
    rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]
  set S : k[X] := P - Polynomial.C c * Q with hS
  have hxc : x - algebraMap k (RatFunc k) c
      = algebraMap k[X] (RatFunc k) S / algebraMap k[X] (RatFunc k) Q := by
    rw [hS, map_sub, map_mul, hcC, ← hnum]
    field_simp
  rcases eq_or_ne S 0 with hS0 | hS0
  · rw [hxc, hS0, map_zero, zero_div, map_zero]
    exact zero_lt_one
  have hSdeg : S.natDegree < Q.natDegree := by
    rw [← hdeg]
    refine natDegree_lt_natDegree hS0 (degree_sub_lt_left ?_ hP0 ?_)
    · rw [degree_C_mul hc0, degree_eq_natDegree hP0, degree_eq_natDegree hQ0, hdeg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀]
      exact leadingCoeff_ne_zero.2 hQ0
  have hxc0 : x - algebraMap k (RatFunc k) c ≠ 0 := by
    rw [hxc]
    exact div_ne_zero (by simpa using hS0) hQF
  rw [valuation_infty_lt_one_iff hxc0, hxc,
    RatFunc.intDegree_div (by simpa using hS0) hQF,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem exists_valuation_infty_sub_lt_one {x : RatFunc k} (hx : (infty k).valuation x ≤ 1) :
    ∃ c : k, (infty k).valuation (x - algebraMap k (RatFunc k) c) < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  rw [valuation_infty_apply hx0, ← WithZero.exp_zero, WithZero.exp_le_exp] at hx
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact ⟨0, by simpa [valuation_infty_lt_one_iff hx0] using hlt⟩
  · exact ⟨_, valuation_infty_sub_leadingCoeff_div_lt_one hx0 heq⟩
variable (k)
@[simp]
theorem degree_infty : (infty k).degree = 1 :=
  (degree_eq_one_iff_forall_exists_valuation_sub_lt_one (infty k)).mpr fun _ hf =>
    exists_valuation_infty_sub_lt_one (((infty k).mem_integers_iff).mp hf)
def inftyResidueFieldEquiv : k ≃ₐ[k] (infty k).ResidueField :=
  residueFieldEquivOfDegreeEqOne (infty k) (degree_infty k)
@[simp]
theorem inftyResidueFieldEquiv_apply (c : k) :
    inftyResidueFieldEquiv k c = algebraMap k (infty k).ResidueField c :=
  residueFieldEquivOfDegreeEqOne_apply _ _ _
instance finiteDimensional_residueField_infty : Module.Finite k (infty k).ResidueField :=
  Module.Finite.equiv (inftyResidueFieldEquiv k).toLinearEquiv
variable {k}
theorem degree_ofPrime_eq_natDegree (p : HeightOneSpectrum (k[X])) {q : k[X]}
    (h : p.asIdeal = Ideal.span {q}) :
    (ofPrime k (RatFunc k) p).degree = q.natDegree := by
  rw [degree_ofPrime, ← finrank_quotient_span_eq_natDegree (K := k) (f := q),
    (Ideal.quotientEquivAlgOfEq k h).toLinearEquiv.finrank_eq]
def adicOfIrreducible {q : k[X]} (hq : Irreducible q) : Place k (RatFunc k) :=
  ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hq)
theorem adicOfIrreducible_def {q : k[X]} (hq : Irreducible q) :
    adicOfIrreducible hq = ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hq) :=
  (rfl)
@[simp]
theorem valuation_adicOfIrreducible {q : k[X]} (hq : Irreducible q) :
    (adicOfIrreducible hq).valuation =
      (HeightOneSpectrum.ofIrreducible hq).valuation (RatFunc k) :=
  valuation_ofPrime k (RatFunc k) _
theorem isUniformizer_adicOfIrreducible {q : k[X]} (hq : Irreducible q) :
    (adicOfIrreducible hq).valuation.IsUniformizer (algebraMap k[X] (RatFunc k) q) :=
  isUniformizer_ofPrime_algebraMap k (RatFunc k) _ (HeightOneSpectrum.ofIrreducible_asIdeal hq)
@[simp]
theorem degree_adicOfIrreducible {q : k[X]} (hq : Irreducible q) :
    (adicOfIrreducible hq).degree = q.natDegree :=
  degree_ofPrime_eq_natDegree _ (HeightOneSpectrum.ofIrreducible_asIdeal hq)
@[simp]
theorem adicOfIrreducible_eq_adicOfIrreducible_iff {q r : k[X]} (hq : Irreducible q)
    (hr : Irreducible r) :
    adicOfIrreducible hq = adicOfIrreducible hr ↔ Associated q r := by
  rw [adicOfIrreducible_def, adicOfIrreducible_def, (ofPrime_injective k (RatFunc k)).eq_iff,
    HeightOneSpectrum.ofIrreducible_eq_ofIrreducible_iff]
def adicOfIrreducibleResidueFieldEquiv {q : k[X]} (hq : Irreducible q) :
    (k[X] ⧸ Ideal.span {q}) ≃ₐ[k] (adicOfIrreducible hq).ResidueField :=
  (Ideal.quotientEquivAlgOfEq k (HeightOneSpectrum.ofIrreducible_asIdeal hq).symm).trans
    ((quotientAlgEquivResidueFieldOfPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hq)).trans
      (AlgEquiv.cast (R := k) (adicOfIrreducible_def hq).symm))
@[simp]
theorem adicOfIrreducibleResidueFieldEquiv_mk {q : k[X]} (hq : Irreducible q) (r : k[X]) :
    adicOfIrreducibleResidueFieldEquiv hq (Ideal.Quotient.mk (Ideal.span {q}) r) =
      AlgEquiv.cast (R := k) (adicOfIrreducible_def hq).symm
        (algebraMap k[X] (ofPrime k (RatFunc k) (HeightOneSpectrum.ofIrreducible hq)).ResidueField
          r) := by
  simp only [adicOfIrreducibleResidueFieldEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, quotientAlgEquivResidueFieldOfPrime_mk]
variable (k)
theorem ofPrime_ne_infty (p : HeightOneSpectrum (k[X])) : ofPrime k (RatFunc k) p ≠ infty k := by
  classical
  intro h
  refine RatFunc.adicValuation_ne_inftyValuation p ?_
  rw [← valuation_ofPrime k (RatFunc k) p, h, valuation_infty]
variable {k}
@[simp]
theorem adicOfIrreducible_ne_infty {q : k[X]} (hq : Irreducible q) :
    adicOfIrreducible hq ≠ infty k := by
  rw [adicOfIrreducible_def]
  exact ofPrime_ne_infty k _
theorem eq_infty_or_exists_eq_ofPrime (P : Place k (RatFunc k)) :
    P = infty k ∨ ∃ p : HeightOneSpectrum (k[X]), P = ofPrime k (RatFunc k) p := by
  classical
  rcases (RatFunc.valuation_isEquiv_infty_or_adic (v := P.valuation)).or with h | ⟨p, hp, -⟩
  · exact Or.inl (eq_of_isEquiv (by rwa [valuation_infty]))
  · exact Or.inr ⟨p, eq_of_isEquiv (by rwa [valuation_ofPrime])⟩
theorem eq_infty_or_exists_eq_adicOfIrreducible (P : Place k (RatFunc k)) :
    P = infty k ∨ ∃ (q : k[X]) (hq : Irreducible q), P = adicOfIrreducible hq := by
  rcases eq_infty_or_exists_eq_ofPrime P with rfl | ⟨p, rfl⟩
  · exact Or.inl rfl
  obtain ⟨q, hqi, -, rfl⟩ := p.exists_monic_irreducible_eq_ofIrreducible
  exact Or.inr ⟨q, hqi, (adicOfIrreducible_def hqi).symm⟩
theorem exists_algebraMap_notMem_integers_iff_eq_infty {P : Place k (RatFunc k)} :
    (∃ f : k[X], algebraMap (k[X]) (RatFunc k) f ∉ P.integers) ↔ P = infty k := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, ?_⟩
  · rcases eq_infty_or_exists_eq_ofPrime P with h | ⟨p, rfl⟩
    · exact h
    · exact absurd (algebraMap_mem_integers_ofPrime k (RatFunc k) p f) hf
  · rintro rfl
    refine ⟨Polynomial.X, ?_⟩
    rw [mem_integers_iff_ord_nonneg, RatFunc.algebraMap_X, ord_infty, RatFunc.intDegree_X]
    omega
theorem X_notMem_integers_iff_eq_infty {P : Place k (RatFunc k)} :
    (RatFunc.X : RatFunc k) ∉ P.integers ↔ P = infty k := by
  refine ⟨fun h ↦ exists_algebraMap_notMem_integers_iff_eq_infty.mp
    ⟨Polynomial.X, by rwa [RatFunc.algebraMap_X]⟩, ?_⟩
  rintro rfl
  rw [mem_integers_iff_ord_nonneg, ord_infty, RatFunc.intDegree_X]
  omega
@[simp]
theorem one_lt_valuation_X_iff_eq_infty {P : Place k (RatFunc k)} :
    1 < P.valuation (RatFunc.X : RatFunc k) ↔ P = infty k := by
  simpa only [mem_integers_iff, not_le] using X_notMem_integers_iff_eq_infty (k := k) (P := P)
theorem X_mem_integers_adicOfIrreducible {q : k[X]} (hq : Irreducible q) :
    (RatFunc.X : RatFunc k) ∈ (adicOfIrreducible hq).integers := by
  by_contra h
  exact adicOfIrreducible_ne_infty hq (X_notMem_integers_iff_eq_infty.mp h)
@[simp]
theorem exists_one_lt_valuation_algebraMap_iff_eq_infty {P : Place k (RatFunc k)} :
    (∃ f : k[X], 1 < P.valuation (algebraMap (k[X]) (RatFunc k) f)) ↔ P = infty k := by
  simpa only [mem_integers_iff, not_le] using
    exists_algebraMap_notMem_integers_iff_eq_infty (k := k) (P := P)
variable (k)
def ratFuncEquiv : Option (HeightOneSpectrum (k[X])) ≃ Place k (RatFunc k) :=
  Equiv.ofBijective (fun p => p.elim (infty k) (ofPrime k (RatFunc k)))
    ⟨by
      rintro (_ | p) (_ | q) h
      · rfl
      · exact absurd h.symm (ofPrime_ne_infty k q)
      · exact absurd h (ofPrime_ne_infty k p)
      · exact congrArg some (ofPrime_injective k (RatFunc k) h), by
      intro P
      rcases eq_infty_or_exists_eq_ofPrime P with rfl | ⟨p, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some p, rfl⟩⟩
@[simp]
theorem ratFuncEquiv_none : ratFuncEquiv k none = infty k := (rfl)
@[simp]
theorem ratFuncEquiv_some (p : HeightOneSpectrum (k[X])) :
    ratFuncEquiv k (some p) = ofPrime k (RatFunc k) p := (rfl)
@[simp]
theorem ratFuncEquiv_symm_infty : (ratFuncEquiv k).symm (infty k) = none := by
  apply (ratFuncEquiv k).injective
  simp
@[simp]
theorem ratFuncEquiv_symm_ofPrime (p : HeightOneSpectrum (k[X])) :
    (ratFuncEquiv k).symm (ofPrime k (RatFunc k) p) = some p := by
  apply (ratFuncEquiv k).injective
  simp
def ratFuncEquivMonicIrreducible :
    Option {q : k[X] // q.Monic ∧ Irreducible q} ≃ Place k (RatFunc k) :=
  (Equiv.optionCongr HeightOneSpectrum.monicIrreducibleEquiv).trans (ratFuncEquiv k)
@[simp]
theorem ratFuncEquivMonicIrreducible_none : ratFuncEquivMonicIrreducible k none = infty k :=
  (rfl)
@[simp]
theorem ratFuncEquivMonicIrreducible_some (q : {q : k[X] // q.Monic ∧ Irreducible q}) :
    ratFuncEquivMonicIrreducible k (some q) = adicOfIrreducible q.2.2 :=
  congrArg (ofPrime k (RatFunc k)) (HeightOneSpectrum.monicIrreducibleEquiv_apply q)
@[simp]
theorem ratFuncEquivMonicIrreducible_symm_infty :
    (ratFuncEquivMonicIrreducible k).symm (infty k) = none := by
  apply (ratFuncEquivMonicIrreducible k).injective
  simp
@[simp]
theorem ratFuncEquivMonicIrreducible_symm_adicOfIrreducible
    (q : {q : k[X] // q.Monic ∧ Irreducible q}) :
    (ratFuncEquivMonicIrreducible k).symm (adicOfIrreducible q.2.2) = some q := by
  apply (ratFuncEquivMonicIrreducible k).injective
  simp
variable {k}
theorem adicOfIrreducible_X_sub_C_injective :
    Function.Injective fun a : k => adicOfIrreducible (irreducible_X_sub_C a) := by
  intro a b h
  have hab := eq_of_monic_of_associated (monic_X_sub_C a) (monic_X_sub_C b)
    ((adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h)
  simpa using congrArg (fun p : k[X] => p.coeff 0) hab
theorem degree_adicOfIrreducible_X_sub_C (a : k) :
    (adicOfIrreducible (irreducible_X_sub_C a)).degree = 1 := by
  simp
theorem eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C {P : Place k (RatFunc k)}
    (hP : P.degree = 1) :
    P = infty k ∨ ∃ a : k, P = adicOfIrreducible (irreducible_X_sub_C a) := by
  rcases eq_infty_or_exists_eq_ofPrime P with rfl | ⟨p, rfl⟩
  · exact Or.inl rfl
  obtain ⟨q, ⟨hqm, _, hspan⟩, -⟩ := p.existsUnique_monic_irreducible_span
  have hq1 : q.natDegree = 1 := (degree_ofPrime_eq_natDegree p hspan).symm.trans hP
  have hqeq : (X - C (-q.coeff 0) : k[X]) = q := by
    rw [map_neg, sub_neg_eq_add]
    exact (hqm.eq_X_add_C hq1).symm
  exact Or.inr ⟨-q.coeff 0, (congrArg (ofPrime k (RatFunc k)) (HeightOneSpectrum.ext (by
    rw [HeightOneSpectrum.ofIrreducible_asIdeal, hqeq, hspan]))).symm⟩
variable (k)
def ratFuncDegreeOneEquiv : Option k ≃ {P : Place k (RatFunc k) // P.degree = 1} :=
  Equiv.ofBijective
    (fun a => a.elim ⟨infty k, degree_infty k⟩ fun b =>
      ⟨adicOfIrreducible (irreducible_X_sub_C b), by simp⟩)
    ⟨by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (ofPrime_ne_infty k _)
      · exact absurd (congrArg Subtype.val h) (ofPrime_ne_infty k _)
      · exact congrArg some (adicOfIrreducible_X_sub_C_injective (congrArg Subtype.val h)),
      fun P => by
      rcases eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C P.2 with h | ⟨a, h⟩
      · exact ⟨none, Subtype.ext h.symm⟩
      · exact ⟨some a, Subtype.ext h.symm⟩⟩
@[simp]
theorem ratFuncDegreeOneEquiv_none :
    (ratFuncDegreeOneEquiv k none : Place k (RatFunc k)) = infty k :=
  (rfl)
@[simp]
theorem ratFuncDegreeOneEquiv_some (a : k) :
    (ratFuncDegreeOneEquiv k (some a) : Place k (RatFunc k)) =
      adicOfIrreducible (irreducible_X_sub_C a) :=
  (rfl)
@[simp]
theorem ratFuncDegreeOneEquiv_symm_infty (h : (infty k).degree = 1) :
    (ratFuncDegreeOneEquiv k).symm ⟨infty k, h⟩ = none :=
  ((ratFuncDegreeOneEquiv k).symm_apply_eq).mpr (Subtype.ext (rfl))
@[simp]
theorem ratFuncDegreeOneEquiv_symm_adicOfIrreducible (a : k)
    (h : (adicOfIrreducible (irreducible_X_sub_C a)).degree = 1) :
    (ratFuncDegreeOneEquiv k).symm ⟨adicOfIrreducible (irreducible_X_sub_C a), h⟩ = some a :=
  ((ratFuncDegreeOneEquiv k).symm_apply_eq).mpr (Subtype.ext (rfl))
theorem infinite_setOf_degree_eq_one_ratFunc [Infinite k] :
    {P : Place k (RatFunc k) | P.degree = 1}.Infinite :=
  Set.infinite_coe_iff.mp (Infinite.of_injective _ (ratFuncDegreeOneEquiv k).injective)
variable {k} in
private theorem exists_injective_degree_eq_adjoin {F : Type*} [Field F] [Algebra k F] {x : F}
    (hx : Transcendental k x) :
    ∃ τ : Place k (RatFunc k) → Place k (IntermediateField.adjoin k {x}),
      Function.Injective τ ∧ ∀ P, (τ P).degree = P.degree :=
  let e := RatFunc.algEquivOfTranscendental x hx
  let τ := equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv fun c ↦ e.commutes c
  ⟨τ, τ.injective, degree_equivOfRingEquiv _ _ _⟩
variable {k} in
theorem exists_degree_eq_one_adjoin {F : Type*} [Field F] [Algebra k F] {x : F}
    (hx : Transcendental k x) : ∃ P : Place k (IntermediateField.adjoin k {x}), P.degree = 1 := by
  obtain ⟨τ, -, hτ⟩ := exists_injective_degree_eq_adjoin hx
  exact ⟨τ (infty k), (hτ _).trans (degree_infty k)⟩
variable {k} in
theorem infinite_setOf_degree_eq_one_adjoin [Infinite k] {F : Type*} [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) :
    {P : Place k (IntermediateField.adjoin k {x}) | P.degree = 1}.Infinite := by
  obtain ⟨τ, hτi, hτ⟩ := exists_injective_degree_eq_adjoin hx
  refine ((infinite_setOf_degree_eq_one_ratFunc k).image hτi.injOn).mono ?_
  rintro _ ⟨P, hP, rfl⟩
  exact (hτ P).trans hP
end Place
end TauCeti
end
end
end

-- TauCeti.FieldTheory.RatFunc.Basic
section
open RatFunc
section
namespace TauCeti.RatFunc
variable {k : Type*} [Field k]
theorem X_sub_C_ne_zero (a : k) : (X - C a : RatFunc k) ≠ 0 := by
  rw [← algebraMap_X, ← algebraMap_C, ← map_sub, Ne,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))]
  exact Polynomial.X_sub_C_ne_zero a
theorem algebraMap_mul_X_zpow_mul_X_sub_one_zpow_ne_zero {c : k} (hc : c ≠ 0)
    (a b : ℤ) : algebraMap k (RatFunc k) c * X ^ a * (X - 1) ^ b ≠ 0 :=
  mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr hc) (zpow_ne_zero a X_ne_zero))
    (zpow_ne_zero b (by simpa using X_sub_C_ne_zero (1 : k)))
end TauCeti.RatFunc
end
end

-- TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
section
section
noncomputable section
open IsDedekindDomain
open Polynomial hiding map_ne_zero
section
namespace TauCeti.Place
end TauCeti.Place
open TauCeti.Place
variable {k : Type*} [Field k]
theorem TauCeti.Place.ord_adicOfIrreducible_algebraMap {q r : k[X]} (hq : Irreducible q) (hr : r ≠ 0) :
    (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) r) = multiplicity q r := by
  rw [adicOfIrreducible_def, ord_ofPrime_algebraMap _ _ _ hr,
    HeightOneSpectrum.ofIrreducible_asIdeal]
  exact_mod_cast multiplicity_eq_of_emultiplicity_eq Ideal.emultiplicity_span_eq_emultiplicity
open scoped Classical in
theorem TauCeti.Place.ord_adicOfIrreducible_algebraMap_irreducible {q p : k[X]} (hq : Irreducible q)
    (hp : Irreducible p) :
    (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) p) =
      if Associated q p then 1 else 0 := by
  rw [ord_adicOfIrreducible_algebraMap hq hp.ne_zero]
  split_ifs with h
  · rw [← multiplicity_eq_of_associated_left h,
      hp.multiplicity_self]
    norm_num
  · rw [Nat.cast_eq_zero, multiplicity_eq_zero (.of_not_isUnit hq.not_isUnit hp.ne_zero)]
    exact fun hdiv ↦ h (hq.associated_of_dvd hp hdiv)
open scoped Classical in
theorem TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree {q r : k[X]} (hq : Irreducible q)
    (hr : Squarefree r) :
    (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) r) = if q ∣ r then 1 else 0 := by
  rw [ord_adicOfIrreducible_algebraMap hq hr.ne_zero]
  have hfin : FiniteMultiplicity q r := .of_not_isUnit hq.not_isUnit hr.ne_zero
  split_ifs with hdvd
  ·
    have hlt : multiplicity q r < 2 := by
      rw [hfin.multiplicity_lt_iff_not_dvd, sq]
      exact fun h ↦ hq.not_isUnit (hr q h)
    have : 1 ≤ multiplicity q r := by
      rwa [← hfin.pow_dvd_iff_le_multiplicity, pow_one]
    omega
  · rw [multiplicity_eq_zero_of_not_dvd hdvd, Nat.cast_zero]
open scoped Classical in
theorem TauCeti.Place.ord_adicOfIrreducible_X {q : k[X]} (hq : Irreducible q) :
    (adicOfIrreducible hq).ord (RatFunc.X : RatFunc k) =
      if Associated q X then 1 else 0 := by
  rw [← RatFunc.algebraMap_X, ord_adicOfIrreducible_algebraMap_irreducible hq irreducible_X]
@[simp]
theorem TauCeti.Place.ord_adicOfIrreducible_X_self :
    (adicOfIrreducible (irreducible_X (R := k))).ord (RatFunc.X : RatFunc k) = 1 := by
  classical
  rw [ord_adicOfIrreducible_X, ite_eq_left (Associated.refl _)]
theorem RatFunc.pow_ne_X {n : ℕ} (hn : 1 < n) (c : RatFunc k) : c ^ n ≠ RatFunc.X := by
  intro h
  have h1 := congrArg (adicOfIrreducible (irreducible_X (R := k))).ord h
  rw [ord_pow, ord_adicOfIrreducible_X_self] at h1
  have := Int.eq_one_of_dvd_one (by positivity) ⟨_, h1.symm⟩
  omega
@[simp]
theorem TauCeti.Place.ord_adicOfIrreducible_X_of_not_associated {q : k[X]} (hq : Irreducible q)
    (h : ¬Associated q X) :
    (adicOfIrreducible hq).ord (RatFunc.X : RatFunc k) = 0 := by
  classical
  rw [ord_adicOfIrreducible_X, ite_eq_right h]
@[simp]
theorem TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self (a : k) :
    (adicOfIrreducible (irreducible_X_sub_C a)).ord (RatFunc.X - RatFunc.C a) = 1 := by
  classical
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
    ord_adicOfIrreducible_algebraMap_irreducible _ (irreducible_X_sub_C a),
    ite_eq_left (Associated.refl _)]
@[simp]
theorem TauCeti.Place.ord_adicOfIrreducible_X_sub_C_of_not_associated {q : k[X]} (hq : Irreducible q) {a : k}
    (h : ¬Associated q (X - C a)) :
    (adicOfIrreducible hq).ord (RatFunc.X - RatFunc.C a) = 0 := by
  classical
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
    ord_adicOfIrreducible_algebraMap_irreducible hq (irreducible_X_sub_C a), ite_eq_right h]
theorem TauCeti.Place.ord_X_eq_zero_of_ne {P : Place k (RatFunc k)}
    (hP0 : P ≠ adicOfIrreducible (irreducible_X (R := k))) (hPinf : P ≠ infty k) :
    P.ord (RatFunc.X : RatFunc k) = 0 := by
  rcases eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · exact absurd rfl hPinf
  · exact ord_adicOfIrreducible_X_of_not_associated hq fun h ↦
      hP0 ((adicOfIrreducible_eq_adicOfIrreducible_iff hq irreducible_X).mpr h)
theorem TauCeti.Place.ord_X_sub_C_eq_zero_of_ne (a : k) {P : Place k (RatFunc k)}
    (hPa : P ≠ adicOfIrreducible (irreducible_X_sub_C a)) (hPinf : P ≠ infty k) :
    P.ord (RatFunc.X - RatFunc.C a) = 0 := by
  rcases eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · exact absurd rfl hPinf
  · exact ord_adicOfIrreducible_X_sub_C_of_not_associated hq fun h ↦
      hPa ((adicOfIrreducible_eq_adicOfIrreducible_iff hq (irreducible_X_sub_C a)).mpr h)
theorem TauCeti.Place.ord_X_sub_C_pos_iff {a : k} {P : Place k (RatFunc k)} :
    0 < P.ord (RatFunc.X - RatFunc.C a) ↔ P = adicOfIrreducible (irreducible_X_sub_C a) := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  by_contra hPa
  by_cases hPinf : P = infty k
  · have h1 : (RatFunc.X - RatFunc.C a : RatFunc k).intDegree = 1 := by
      rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, RatFunc.intDegree_polynomial,
        natDegree_X_sub_C, Nat.cast_one]
    rw [hPinf, ord_infty, h1] at h
    omega
  · rw [ord_X_sub_C_eq_zero_of_ne a hPa hPinf] at h
    exact h.false
theorem TauCeti.Place.ord_X_pos_iff {P : Place k (RatFunc k)} :
    0 < P.ord (RatFunc.X : RatFunc k) ↔ P = adicOfIrreducible (irreducible_X (R := k)) := by
  simpa using ord_X_sub_C_pos_iff (a := (0 : k)) (P := P)
theorem TauCeti.Place.ord_algebraMap_mul_X_zpow_mul_X_sub_one_zpow (P : Place k (RatFunc k)) {c : k}
    (hc : c ≠ 0) (a b : ℤ) :
    P.ord (algebraMap k (RatFunc k) c * RatFunc.X ^ a * (RatFunc.X - 1) ^ b) =
      a * P.ord RatFunc.X + b * P.ord (RatFunc.X - 1) := by
  have hc' : algebraMap k (RatFunc k) c ≠ 0 := (map_ne_zero _).mpr hc
  have hXa : (RatFunc.X : RatFunc k) ^ a ≠ 0 := zpow_ne_zero a RatFunc.X_ne_zero
  have hX1 : (RatFunc.X - 1 : RatFunc k) ≠ 0 := by simpa using RatFunc.X_sub_C_ne_zero (1 : k)
  rw [P.ord_mul (mul_ne_zero hc' hXa) (zpow_ne_zero b hX1), P.ord_mul hc' hXa,
    ord_algebraMap, ord_zpow, ord_zpow, zero_add]
theorem TauCeti.Place.ord_adicOfIrreducible_X_algebraMap_mul_X_zpow_mul_X_sub_one_zpow {c : k} (hc : c ≠ 0)
    (a b : ℤ) :
    (adicOfIrreducible (irreducible_X (R := k))).ord
      (algebraMap k (RatFunc k) c * RatFunc.X ^ a * (RatFunc.X - 1) ^ b) = a := by
  have h : ¬Associated (X : k[X]) (X - C 1) := fun h ↦ by
    simpa using congrArg (eval 0) (eq_of_monic_of_associated monic_X (monic_X_sub_C 1) h)
  have h1 := ord_adicOfIrreducible_X_sub_C_of_not_associated (irreducible_X (R := k)) h
  rw [map_one RatFunc.C] at h1
  rw [ord_algebraMap_mul_X_zpow_mul_X_sub_one_zpow _ hc, ord_adicOfIrreducible_X_self, h1]
  ring
theorem TauCeti.Place.ord_adicOfIrreducible_X_sub_one_algebraMap_mul_X_zpow_mul_X_sub_one_zpow {c : k}
    (hc : c ≠ 0) (a b : ℤ) :
    (adicOfIrreducible (irreducible_X_sub_C (1 : k))).ord
      (algebraMap k (RatFunc k) c * RatFunc.X ^ a * (RatFunc.X - 1) ^ b) = b := by
  have h : ¬Associated (X - C 1 : k[X]) X := fun h ↦ by
    simpa using congrArg (eval 0) (eq_of_monic_of_associated (monic_X_sub_C 1) monic_X h)
  have h1 := ord_adicOfIrreducible_X_sub_C_self (1 : k)
  rw [map_one RatFunc.C] at h1
  rw [ord_algebraMap_mul_X_zpow_mul_X_sub_one_zpow _ hc,
    ord_adicOfIrreducible_X_of_not_associated _ h, h1]
  ring
theorem TauCeti.Place.ord_infty_algebraMap_mul_X_zpow_mul_X_sub_one_zpow {c : k} (hc : c ≠ 0) (a b : ℤ) :
    (infty k).ord (algebraMap k (RatFunc k) c * RatFunc.X ^ a * (RatFunc.X - 1) ^ b) =
      -(a + b) := by
  have h1 : (RatFunc.X - 1 : RatFunc k).intDegree = 1 := by
    rw [← RatFunc.algebraMap_X, ← map_one (algebraMap k[X] (RatFunc k)), ← map_sub, ← C_1,
      RatFunc.intDegree_polynomial, natDegree_X_sub_C, Nat.cast_one]
  rw [ord_algebraMap_mul_X_zpow_mul_X_sub_one_zpow _ hc, ord_infty, ord_infty, RatFunc.intDegree_X,
    h1]
  ring
theorem TauCeti.Place.exists_gcd_ord_algebraMap_mul_X_zpow_mul_X_sub_one_zpow_eq_one {n : ℕ} {c : k}
    (hc : c ≠ 0) {a b : ℤ} (hcop : Int.gcd n a = 1 ∨ Int.gcd n b = 1 ∨ Int.gcd n (a + b) = 1) :
    ∃ P : Place k (RatFunc k), Int.gcd n
      (P.ord (algebraMap k (RatFunc k) c * RatFunc.X ^ a * (RatFunc.X - 1) ^ b)) = 1 := by
  rcases hcop with h | h | h
  · exact ⟨_, by rwa [ord_adicOfIrreducible_X_algebraMap_mul_X_zpow_mul_X_sub_one_zpow hc]⟩
  · exact ⟨_, by
      rwa [ord_adicOfIrreducible_X_sub_one_algebraMap_mul_X_zpow_mul_X_sub_one_zpow hc]⟩
  · exact ⟨_, by rwa [ord_infty_algebraMap_mul_X_zpow_mul_X_sub_one_zpow hc, Int.gcd_neg]⟩
theorem TauCeti.Place.ord_adicOfIrreducible {q : k[X]} (hq : Irreducible q) {f : RatFunc k} (hf : f ≠ 0) :
    (adicOfIrreducible hq).ord f =
      (multiplicity q f.num : ℤ) - multiplicity q f.denom := by
  calc
    (adicOfIrreducible hq).ord f =
        (adicOfIrreducible hq).ord
          (algebraMap k[X] (RatFunc k) f.num / algebraMap k[X] (RatFunc k) f.denom) :=
      congrArg (adicOfIrreducible hq).ord (RatFunc.num_div_denom f).symm
    _ = (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) f.num) -
          (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) f.denom) :=
      (adicOfIrreducible hq).ord_div (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hf))
        (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
    _ = (multiplicity q f.num : ℤ) - multiplicity q f.denom := by
      rw [ord_adicOfIrreducible_algebraMap hq (RatFunc.num_ne_zero hf),
        ord_adicOfIrreducible_algebraMap hq (RatFunc.denom_ne_zero f)]
private theorem TauCeti.Place.not_dvd_right_of_dvd_left {q a b : k[X]} (hq : Irreducible q)
    (hab : IsCoprime a b) (ha : q ∣ a) : ¬q ∣ b := by
  intro hb
  exact hq.not_isUnit (hab.isUnit_of_dvd' ha hb)
@[simp]
theorem TauCeti.Place.ord_adicOfIrreducible_pos_iff {q : k[X]} (hq : Irreducible q) {f : RatFunc k}
    (hf : f ≠ 0) :
    0 < (adicOfIrreducible hq).ord f ↔ q ∣ f.num := by
  rw [ord_adicOfIrreducible hq hf]
  have hfin : FiniteMultiplicity q f.num :=
    .of_not_isUnit hq.not_isUnit (RatFunc.num_ne_zero hf)
  constructor
  · intro h
    apply (multiplicity_ne_zero hfin).mp
    omega
  · intro hnum
    have hnum' : multiplicity q f.num ≠ 0 := (multiplicity_ne_zero hfin).mpr hnum
    have hden : multiplicity q f.denom = 0 :=
      multiplicity_eq_zero_of_not_dvd
        (not_dvd_right_of_dvd_left hq f.isCoprime_num_denom hnum)
    omega
@[simp]
theorem TauCeti.Place.ord_adicOfIrreducible_neg_iff {q : k[X]} (hq : Irreducible q) {f : RatFunc k} :
    (adicOfIrreducible hq).ord f < 0 ↔ q ∣ f.denom := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp only [ord_zero, lt_self_iff_false, RatFunc.denom_zero, false_iff]
    exact hq.not_dvd_one
  · rw [ord_adicOfIrreducible hq hf]
    have hfin : FiniteMultiplicity q f.denom :=
      .of_not_isUnit hq.not_isUnit (RatFunc.denom_ne_zero f)
    constructor
    · intro h
      apply (multiplicity_ne_zero hfin).mp
      omega
    · intro hden
      have hnum : multiplicity q f.num = 0 :=
        multiplicity_eq_zero_of_not_dvd
          (not_dvd_right_of_dvd_left hq f.isCoprime_num_denom.symm hden)
      have hden' : multiplicity q f.denom ≠ 0 := (multiplicity_ne_zero hfin).mpr hden
      omega
@[simp]
theorem TauCeti.Place.ord_adicOfIrreducible_eq_zero_iff {q : k[X]} (hq : Irreducible q) {f : RatFunc k}
    (hf : f ≠ 0) :
    (adicOfIrreducible hq).ord f = 0 ↔ ¬q ∣ f.num ∧ ¬q ∣ f.denom := by
  simp only [← ord_adicOfIrreducible_pos_iff hq hf, ← ord_adicOfIrreducible_neg_iff hq]
  omega
@[simp]
theorem TauCeti.Place.valuation_ofIrreducible_le_one_iff {q : k[X]} (hq : Irreducible q)
    (f : RatFunc k) :
    (HeightOneSpectrum.ofIrreducible hq).valuation (RatFunc k) f ≤ 1 ↔
      ¬q ∣ f.denom := by
  rw [← valuation_adicOfIrreducible hq, ← (adicOfIrreducible hq).mem_integers_iff,
    (adicOfIrreducible hq).mem_integers_iff_ord_nonneg, ← not_lt,
    ord_adicOfIrreducible_neg_iff hq]
theorem TauCeti.Place.forall_ord_adicOfIrreducible_nonneg_iff {f : RatFunc k} :
    (∀ (q : k[X]) (hq : Irreducible q), 0 ≤ (adicOfIrreducible hq).ord f) ↔
      ∃ p : k[X], algebraMap k[X] (RatFunc k) p = f := by
  constructor
  · intro h
    refine RingHom.mem_range.mp (HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := k[X]) (RatFunc k) f fun v ↦ ?_)
    obtain ⟨q, hq, -, rfl⟩ := v.exists_monic_irreducible_eq_ofIrreducible
    rw [valuation_ofIrreducible_le_one_iff hq, ← ord_adicOfIrreducible_neg_iff hq, not_lt]
    exact h q hq
  · rintro ⟨p, rfl⟩ q hq
    rw [adicOfIrreducible_def]
    exact ord_ofPrime_algebraMap_nonneg k (RatFunc k) _ p
theorem TauCeti.Place.residue_adicOfIrreducible_eq_zero_iff {q : k[X]} (hq : Irreducible q)
    (f : (adicOfIrreducible hq).integers) :
    IsLocalRing.residue (adicOfIrreducible hq).integers f = 0 ↔
      q ∣ (f : RatFunc k).num := by
  rcases eq_or_ne (f : RatFunc k) 0 with hf | hf
  · have : f = 0 := Subtype.ext hf
    subst f
    simp [RatFunc.num_zero]
  · rw [(adicOfIrreducible hq).residue_eq_zero_iff_ord_pos hf,
      ord_adicOfIrreducible_pos_iff hq hf]
@[simp]
theorem TauCeti.Place.residue_X_adicOfIrreducible_X_sub_C (a : k) :
    IsLocalRing.residue (adicOfIrreducible (irreducible_X_sub_C a)).integers
        ⟨RatFunc.X, X_mem_integers_adicOfIrreducible _⟩ =
      algebraMap k (adicOfIrreducible (irreducible_X_sub_C a)).ResidueField a := by
  rw [IsScalarTower.algebraMap_apply k (adicOfIrreducible (irreducible_X_sub_C a)).integers,
    IsLocalRing.ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub,
    residue_adicOfIrreducible_eq_zero_iff]
  have h : ((⟨RatFunc.X, X_mem_integers_adicOfIrreducible _⟩ -
      algebraMap k (adicOfIrreducible (irreducible_X_sub_C a)).integers a :
        (adicOfIrreducible (irreducible_X_sub_C a)).integers) : RatFunc k) =
      algebraMap k[X] (RatFunc k) (X - C a) := by
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h, RatFunc.num_algebraMap]
end
end
end
end

-- TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
section
section
noncomputable section
open IsDedekindDomain Polynomial
namespace TauCeti
open AlgebraicGeometry
variable {k : Type*} [Field k]
theorem Divisor.principal_irreducible {p : k[X]} (hp : Irreducible p) :
    Divisor.principal (IsFunctionField.ratFunc k)
        (Units.mk0 (algebraMap k[X] (RatFunc k) p)
          (RatFunc.algebraMap_ne_zero hp.ne_zero)) =
      WeilDivisor.ofPoint (Place.adicOfIrreducible hp) -
        p.natDegree • WeilDivisor.ofPoint (Place.infty k) := by
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, Units.val_mk0]
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · simp [WeilDivisor.coeff_ofPoint_of_ne (Place.adicOfIrreducible_ne_infty hp).symm]
  · rw [Place.ord_adicOfIrreducible_algebraMap_irreducible hq hp]
    by_cases hqp : Associated q p
    · rw [(Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq hp).mpr hqp]
      simp [WeilDivisor.coeff_ofPoint_of_ne (Place.adicOfIrreducible_ne_infty hp), hqp]
    · simp [WeilDivisor.coeff_ofPoint_of_ne (Place.adicOfIrreducible_ne_infty hq),
        WeilDivisor.coeff_ofPoint_of_ne fun h ↦
          hqp ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq hp).mp h), hqp]
theorem Divisor.principal_X :
    Divisor.principal (IsFunctionField.ratFunc k)
        (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero) =
      WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X (R := k))) -
        WeilDivisor.ofPoint (Place.infty k) := by
  have hX : Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero =
      Units.mk0 (algebraMap k[X] (RatFunc k) X)
        (RatFunc.algebraMap_ne_zero (irreducible_X (R := k)).ne_zero) :=
    Units.ext RatFunc.algebraMap_X.symm
  rw [hX, Divisor.principal_irreducible, natDegree_X, one_nsmul]
theorem AlgebraicGeometry.WeilDivisor.degree_principal_irreducible {p : k[X]}
    (hp : Irreducible p) :
    WeilDivisor.degree (Divisor.principal (IsFunctionField.ratFunc k)
        (Units.mk0 (algebraMap k[X] (RatFunc k) p) (RatFunc.algebraMap_ne_zero hp.ne_zero))) =
      1 - (p.natDegree : ℤ) := by
  rw [Divisor.principal_irreducible hp, map_sub, map_nsmul, WeilDivisor.degree_ofPoint,
    WeilDivisor.degree_ofPoint, nsmul_one]
theorem Divisor.principal_X_sq_add_one (h : Irreducible (X ^ 2 + 1 : k[X])) :
    Divisor.principal (IsFunctionField.ratFunc k)
        (Units.mk0 (algebraMap k[X] (RatFunc k) (X ^ 2 + 1))
          (RatFunc.algebraMap_ne_zero h.ne_zero)) =
      WeilDivisor.ofPoint (Place.adicOfIrreducible h) -
        2 • WeilDivisor.ofPoint (Place.infty k) := by
  simpa using Divisor.principal_irreducible h
theorem AlgebraicGeometry.WeilDivisor.degree_principal_X_sq_add_one
    (h : Irreducible (X ^ 2 + 1 : k[X])) :
    WeilDivisor.degree (Divisor.principal (IsFunctionField.ratFunc k)
        (Units.mk0 (algebraMap k[X] (RatFunc k) (X ^ 2 + 1))
          (RatFunc.algebraMap_ne_zero h.ne_zero))) = -1 := by
  rw [WeilDivisor.degree_principal_irreducible h]
  norm_num
@[simp]
theorem Divisor.poles_X :
    Divisor.poles (IsFunctionField.ratFunc k)
        (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero) =
      WeilDivisor.ofPoint (Place.infty k) := by
  have hne := Place.adicOfIrreducible_ne_infty (irreducible_X (R := k))
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_poles, ← Divisor.coeff_principal (IsFunctionField.ratFunc k),
    Divisor.principal_X, WeilDivisor.coeff_sub]
  by_cases hP : P = Place.infty k
  · subst hP
    simp [WeilDivisor.coeff_ofPoint_of_ne hne.symm]
  · by_cases hP' : P = Place.adicOfIrreducible (irreducible_X (R := k))
    · subst hP'
      simp [WeilDivisor.coeff_ofPoint_of_ne hne]
    · simp [WeilDivisor.coeff_ofPoint_of_ne hP, WeilDivisor.coeff_ofPoint_of_ne hP']
theorem Divisor.degree_poles_eq_max_natDegree (z : (RatFunc k)ˣ) :
    Divisor.degree (Divisor.poles (IsFunctionField.ratFunc k) z) =
      max (z : RatFunc k).num.natDegree (z : RatFunc k).denom.natDegree := by
  by_cases hz : IsAlgebraic k (z : RatFunc k)
  · obtain ⟨c, hc⟩ := not_not.mp fun h ↦ RatFunc.transcendental_of_ne_C (z : RatFunc k) h hz
    have hpoles : Divisor.poles (IsFunctionField.ratFunc k) z = 0 :=
      WeilDivisor.ext fun P ↦ by simp [P.ord_eq_zero_of_isAlgebraic hz]
    rw [hpoles, hc]
    simp
  · rw [Divisor.degree_poles _ _ hz, RatFunc.finrank_eq_max_natDegree]
theorem Divisor.degree_zeros_algebraMap {f : k[X]} (hf : f ≠ 0) :
    Divisor.degree (Divisor.zeros (IsFunctionField.ratFunc k)
      (Units.mk0 (algebraMap k[X] (RatFunc k) f) (RatFunc.algebraMap_ne_zero hf))) =
        (f.natDegree : ℤ) := by
  set z := Units.mk0 (algebraMap k[X] (RatFunc k) f) (RatFunc.algebraMap_ne_zero hf)
  have hzp : Divisor.degree (Divisor.zeros (IsFunctionField.ratFunc k) z) =
      Divisor.degree (Divisor.poles (IsFunctionField.ratFunc k) z) := by
    have := Divisor.degree_principal (IsFunctionField.ratFunc k) z
    rw [← Divisor.zeros_sub_poles, Divisor.degree_sub] at this
    omega
  rw [hzp, Divisor.degree_poles_eq_max_natDegree]
  simp [z, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
end TauCeti
end
end
end

-- TauCeti.RingTheory.DedekindDomain.Factorization
section
section
namespace IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
noncomputable def unitOfPrime (v : HeightOneSpectrum R) (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
@[simp]
theorem coe_unitOfPrime (v : HeightOneSpectrum R) (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] :
    (v.unitOfPrime K : FractionalIdeal R⁰ K) = v.asIdeal := by
  rw [unitOfPrime]
  exact Units.val_mk0 _
theorem le_count_associates_iff_le_pow {A : Type*} [CommRing A] [IsDedekindDomain A]
    (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]
end IsDedekindDomain.HeightOneSpectrum
namespace IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
theorem exists_finset_forall_dvd_exists_associated {n : R} (hn : n ≠ 0) :
    ∃ M : Finset R, (∀ μ ∈ M, μ ∣ n) ∧ ∀ μ, μ ∣ n → ∃ μ₀ ∈ M, Associated μ₀ μ := by
  classical
  have hn' : Ideal.span {n} ≠ 0 := by
    rwa [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  have : Fintype {I : Ideal R // I ∣ Ideal.span {n}} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd _ hn'
  have : Finite ↥{I : Ideal R | I ∣ Ideal.span {n}} :=
    Finite.of_fintype {I : Ideal R // I ∣ Ideal.span {n}}
  have hfin : ((fun μ : R ↦ Ideal.span {μ}) '' {μ | μ ∣ n}).Finite := by
    refine (Set.toFinite {I : Ideal R | I ∣ Ideal.span {n}}).subset ?_
    rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨c, rfl⟩ := hμ
    exact ⟨Ideal.span {c}, (Ideal.span_singleton_mul_span_singleton _ _).symm⟩
  obtain ⟨u, hus, hbij⟩ := Set.exists_subset_bijOn {μ : R | μ ∣ n} fun μ ↦ Ideal.span {μ}
  have hu : u.Finite := Set.Finite.of_finite_image (hbij.image_eq ▸ hfin) hbij.injOn
  refine ⟨hu.toFinset, fun μ hμ ↦ hus (hu.mem_toFinset.mp hμ), fun μ hμ ↦ ?_⟩
  obtain ⟨μ₀, hμ₀, he⟩ := hbij.surjOn ⟨μ, hμ, rfl⟩
  exact ⟨μ₀, hu.mem_toFinset.mpr hμ₀, Ideal.span_singleton_eq_span_singleton.mp he⟩
end IsDedekindDomain
open IsDedekindDomain
namespace Ideal
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
theorem hasFiniteMulSupport_asIdeal_pow_of_le_count {I : Ideal R} (hI : I ≠ 0)
    (e : HeightOneSpectrum R → ℕ)
    (he : ∀ v, e v ≤ (Associates.mk v.asIdeal).count (Associates.mk I).factors) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum R => v.asIdeal ^ e v := by
  refine (Ideal.hasFiniteMulSupport hI).subset fun v hv => ?_
  simp only [Function.mem_mulSupport, ne_eq, IsDedekindDomain.HeightOneSpectrum.maxPowDividing,
    Ideal.one_eq_top, Ideal.pow_eq_top_iff, v.isPrime.ne_top, false_or] at hv ⊢
  exact fun hcount => hv (Nat.le_zero.1 (hcount ▸ he v))
theorem count_finprod_asIdeal_pow {e : HeightOneSpectrum R → ℕ}
    (he : Function.HasFiniteMulSupport fun v : HeightOneSpectrum R => v.asIdeal ^ e v)
    (v : HeightOneSpectrum R) :
    (Associates.mk v.asIdeal).count
      (Associates.mk (∏ᶠ w : HeightOneSpectrum R, w.asIdeal ^ e w)).factors = e v := by
  have hexp : ∀ᶠ w : HeightOneSpectrum R in Filter.cofinite, (e w : ℤ) = 0 := by
    rw [Filter.eventually_cofinite]
    refine he.subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq, Nat.cast_eq_zero, Function.mem_mulSupport, ne_eq,
      Ideal.one_eq_top, Ideal.pow_eq_top_iff, w.isPrime.ne_top, false_or] at hw ⊢
    exact hw
  rw [← Nat.cast_inj (R := ℤ),
    ← FractionalIdeal.count_coeIdeal (FractionRing R) v
      (finprod_ne_zero fun w => pow_ne_zero _ w.ne_bot),
    FractionalIdeal.coeIdeal_finprod (nonZeroDivisors R) (FractionRing R) le_rfl]
  simp_rw [FractionalIdeal.coeIdeal_pow, ← zpow_natCast]
  exact FractionalIdeal.count_finprod (FractionRing R) v _ hexp
end Ideal
open IsDedekindDomain
namespace FractionalIdeal
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
lemma hasFiniteMulSupport_zpow_count {G : Type*} [DivInvMonoid G] (I : FractionalIdeal R⁰ K)
    (f : HeightOneSpectrum R → G) :
    (Function.mulSupport fun v : HeightOneSpectrum R ↦ f v ^ count K v I).Finite := by
  refine (Filter.eventually_cofinite.mp (finite_factors I)).subset fun v hv hc ↦ ?_
  exact hv (by simp only [hc, zpow_zero])
lemma hasFiniteMulSupport_unitOfPrime_zpow (I : (FractionalIdeal R⁰ K)ˣ) :
    (Function.mulSupport fun v : HeightOneSpectrum R ↦
      v.unitOfPrime K ^ count K v (I : FractionalIdeal R⁰ K)).Finite :=
  hasFiniteMulSupport_zpow_count (I : FractionalIdeal R⁰ K) (fun v ↦ v.unitOfPrime K)
lemma finprod_unitOfPrime_zpow_count (I : (FractionalIdeal R⁰ K)ˣ) :
    I = ∏ᶠ v : HeightOneSpectrum R,
      v.unitOfPrime K ^ count K v (I : FractionalIdeal R⁰ K) := by
  have hmap : ((∏ᶠ v : HeightOneSpectrum R,
        v.unitOfPrime K ^ count K v (I : FractionalIdeal R⁰ K)) :
        (FractionalIdeal R⁰ K)ˣ) =
      ∏ᶠ v : HeightOneSpectrum R,
        ((v.unitOfPrime K ^ count K v (I : FractionalIdeal R⁰ K) :
          (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) :=
    MonoidHom.map_finprod (Units.coeHom (FractionalIdeal R⁰ K))
      (hasFiniteMulSupport_unitOfPrime_zpow I)
  refine Units.ext ?_
  rw [hmap]
  simp only [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
  exact (finprod_heightOneSpectrum_factorization' (K := K)
    (I := (I : FractionalIdeal R⁰ K)) (Units.ne_zero I)).symm
lemma mem_closure_unitOfPrime_of_count_eq_zero {T : Set (HeightOneSpectrum R)}
    {I : (FractionalIdeal R⁰ K)ˣ} (h : ∀ v ∉ T, count K v (I : FractionalIdeal R⁰ K) = 0) :
    I ∈ Subgroup.closure ((fun v : HeightOneSpectrum R ↦ v.unitOfPrime K) '' T) := by
  classical
  have hfin := hasFiniteMulSupport_unitOfPrime_zpow I
  rw [finprod_unitOfPrime_zpow_count I,
    finprod_eq_prod_of_mulSupport_toFinset_subset _ hfin subset_rfl]
  refine Subgroup.prod_mem _ fun v hv ↦
    Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_image_of_mem _ ?_)) _
  by_contra hvT
  exact hfin.mem_toFinset.mp hv (by simp only [h v hvT, zpow_zero])
theorem count_div {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
    [IsFractionRing A K] (w : HeightOneSpectrum A) {I J : FractionalIdeal A⁰ K} (hI : I ≠ 0)
    (hJ : J ≠ 0) : count K w (I / J) = count K w I - count K w J := by
  rw [div_eq_mul_inv, count_mul K w hI (inv_ne_zero hJ), count_inv]
  ring
theorem count_spanSingleton_div {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K]
    [Algebra A K] [IsFractionRing A K] (w : HeightOneSpectrum A) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    count K w (spanSingleton A⁰ (x / y)) =
      count K w (spanSingleton A⁰ x) - count K w (spanSingleton A⁰ y) := by
  rw [← spanSingleton_div_spanSingleton, count_div K w (spanSingleton_ne_zero_iff.mpr hx)
    (spanSingleton_ne_zero_iff.mpr hy)]
section PrincipalIdeal
variable {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
  [IsFractionRing A K]
private lemma count_spanSingleton_eq_neg_log_intValuation (v : HeightOneSpectrum A) (r : A)
    (hr : r ≠ 0) :
    count K v (spanSingleton A⁰ (algebraMap A K r)) = -WithZero.log (v.intValuation r) := by
  have hspan : (Ideal.span {r} : Ideal A) ≠ 0 := by
    simpa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hr
  rw [← coeIdeal_span_singleton (S := A⁰) (P := K) r, count_coeIdeal K v hspan,
    v.intValuation_if_neg hr, WithZero.log_exp]
  ring
theorem count_spanSingleton_algebraMap_eq_zero_of_notMem (v : HeightOneSpectrum A) {a : A}
    (ha : a ∉ v.asIdeal) :
    count K v (spanSingleton A⁰ (algebraMap A K a)) = 0 := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h.symm ▸ v.asIdeal.zero_mem)
  simpa [HeightOneSpectrum.intValuation_eq_one_iff.mpr ha] using
    count_spanSingleton_eq_neg_log_intValuation K v a ha0
theorem count_toPrincipalIdeal_eq_neg_log_valuation (v : HeightOneSpectrum A) (u : Kˣ) :
    count K v (toPrincipalIdeal A K u : FractionalIdeal A⁰ K) =
      -WithZero.log (v.valuation K (u : K)) := by
  obtain ⟨n, d, hnd⟩ := IsLocalization.exists_mk'_eq A⁰ (u : K)
  have hn : n ≠ 0 := by
    intro hn
    apply u.ne_zero
    rw [← hnd, hn, IsFractionRing.mk'_eq_div, map_zero, zero_div]
  have hd : (d : A) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hval : v.valuation K (u : K) = v.intValuation n / v.intValuation (d : A) :=
    hnd ▸ v.valuation_of_mk'
  rw [hval, coe_toPrincipalIdeal, ← hnd, IsFractionRing.mk'_eq_div,
    count_spanSingleton_div K v ((not_congr IsFractionRing.to_map_eq_zero_iff).mpr hn)
      ((not_congr IsFractionRing.to_map_eq_zero_iff).mpr hd),
    count_spanSingleton_eq_neg_log_intValuation K v n hn,
    count_spanSingleton_eq_neg_log_intValuation K v (d : A) hd,
    WithZero.log_div (v.intValuation_ne_zero n hn) (v.intValuation_ne_zero (d : A) hd)]
  ring
end PrincipalIdeal
theorem valuation_le_one_of_mem_of_count_nonneg {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (I : FractionalIdeal R⁰ K) (v : HeightOneSpectrum R) (hI : 0 ≤ count K v I)
    {x : K} (hx : x ∈ I) : v.valuation K x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hcount := count_mono K v (spanSingleton_ne_zero_iff.mpr hx0)
    (spanSingleton_le_iff_mem.mpr hx)
  have hprincipal := count_toPrincipalIdeal_eq_neg_log_valuation K v (Units.mk0 x hx0)
  rw [coe_toPrincipalIdeal, Units.val_mk0] at hprincipal
  rw [hprincipal] at hcount
  exact WithZero.le_exp_of_log_le (neg_nonneg.mp (hI.trans hcount))
end FractionalIdeal
end
end

-- TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.Basic
section
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped nonZeroDivisors
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable def adicOrd (v : HeightOneSpectrum R) : Additive Kˣ →+ ℤ :=
  -MonoidHom.toAdditiveLeft (v.valuationOfNeZero (K := K))
variable {R K}
private lemma log_eq_zero_iff_eq_one {x : ℤᵐ⁰} (hx : x ≠ 0) :
    WithZero.log x = 0 ↔ x = 1 := by
  constructor
  · intro h
    have hx' := WithZero.exp_log hx
    rw [h, WithZero.exp_zero] at hx'
    exact hx'.symm
  · intro h
    rw [h, WithZero.log_one]
@[simp]
lemma adicOrd_apply (v : HeightOneSpectrum R) (u : Additive Kˣ) :
    adicOrd R K v u = -WithZero.log (v.valuation K ((Additive.toMul u : Kˣ) : K)) := by
  rw [adicOrd, AddMonoidHom.neg_apply, MonoidHom.coe_toAdditiveLeft, Function.comp_apply,
    Function.comp_apply, ← valuationOfNeZero_eq]
  rfl
lemma adicOrd_ofMul (v : HeightOneSpectrum R) (u : Kˣ) :
    adicOrd R K v (Additive.ofMul u) = -WithZero.log (v.valuation K (u : K)) := by
  rw [adicOrd_apply]
  rfl
lemma adicOrd_nonneg_iff (v : HeightOneSpectrum R) (u : Additive Kˣ) :
    0 ≤ adicOrd R K v u ↔ v.valuation K ((Additive.toMul u : Kˣ) : K) ≤ 1 := by
  have hu : v.valuation K ((Additive.toMul u : Kˣ) : K) ≠ 0 :=
    (v.valuation K).ne_zero_iff.mpr (Units.ne_zero _)
  rw [adicOrd_apply, neg_nonneg, ← WithZero.log_one (M := ℤ),
    WithZero.log_le_log hu one_ne_zero]
private lemma adicOrd_ne_zero_mem_support_union (v : HeightOneSpectrum R) (u : Additive Kˣ)
    (h : adicOrd R K v u ≠ 0) :
    v ∈ HeightOneSpectrum.Support R ((Additive.toMul u : Kˣ) : K) ∪
      HeightOneSpectrum.Support R (((Additive.toMul u : Kˣ) : K)⁻¹) := by
  set k : K := ((Additive.toMul u : Kˣ) : K) with hk
  have hk0 : k ≠ 0 := Units.ne_zero _
  have hlog : WithZero.log (v.valuation K k) ≠ 0 := by
    simpa [adicOrd_apply, ← hk, neg_ne_zero] using h
  have hval : v.valuation K k ≠ 0 := (v.valuation K).ne_zero_iff.mpr hk0
  have hne_one : v.valuation K k ≠ 1 := fun h => hlog ((log_eq_zero_iff_eq_one hval).2 h)
  rcases lt_or_gt_of_ne hne_one with hlt | hgt
  · refine Or.inr ?_
    rw [HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀]
    exact (one_lt_inv₀ (WithZero.pos_iff_ne_zero.mpr hval)).mpr hlt
  · exact Or.inl hgt
lemma adicOrd_eq_fractionalIdeal_count (v : HeightOneSpectrum R) (u : Additive Kˣ) :
    adicOrd R K v u =
      FractionalIdeal.count K v
        (toPrincipalIdeal R K (Additive.toMul u) : FractionalIdeal R⁰ K) := by
  rw [adicOrd_apply, FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation]
variable (R K)
noncomputable def OrderSystem.ofDedekindDomain :
    OrderSystem (HeightOneSpectrum R) (Additive Kˣ) where
  ord v := adicOrd R K v
  finite_support u := by
    refine Set.Finite.subset
      ((HeightOneSpectrum.Support.finite (R := R) (K := K)
          ((Additive.toMul u : Kˣ) : K)).union
        (HeightOneSpectrum.Support.finite (R := R) (K := K)
          (((Additive.toMul u : Kˣ) : K)⁻¹))) ?_
    intro v hv
    exact adicOrd_ne_zero_mem_support_union (R := R) (K := K) v u hv
@[simp]
lemma OrderSystem.ofDedekindDomain_ord (v : HeightOneSpectrum R) :
    (OrderSystem.ofDedekindDomain R K).ord v = adicOrd R K v :=
  rfl
lemma coeff_principalDivisor_eq_neg_log_valuation (u : Additive Kˣ) (v : HeightOneSpectrum R) :
    coeff ((OrderSystem.ofDedekindDomain R K).principalDivisor u) v =
      -WithZero.log (v.valuation K ((Additive.toMul u : Kˣ) : K)) := by
  rw [OrderSystem.coeff_principalDivisor, OrderSystem.ofDedekindDomain_ord, adicOrd_apply]
lemma coeff_principalDivisor_eq_fractionalIdeal_count (u : Additive Kˣ) (v : HeightOneSpectrum R) :
    coeff ((OrderSystem.ofDedekindDomain R K).principalDivisor u) v =
      FractionalIdeal.count K v
        (toPrincipalIdeal R K (Additive.toMul u) : FractionalIdeal R⁰ K) := by
  rw [OrderSystem.coeff_principalDivisor, OrderSystem.ofDedekindDomain_ord,
    adicOrd_eq_fractionalIdeal_count]
lemma mem_support_principalDivisor_iff_valuation_ne_one (u : Additive Kˣ)
    (v : HeightOneSpectrum R) :
    v ∈ ((OrderSystem.ofDedekindDomain R K).principalDivisor u).support ↔
      v.valuation K ((Additive.toMul u : Kˣ) : K) ≠ 1 := by
  have hu : v.valuation K ((Additive.toMul u : Kˣ) : K) ≠ 0 :=
    (v.valuation K).ne_zero_iff.mpr (Units.ne_zero _)
  rw [WeilDivisor.mem_support_iff]
  rw [coeff_principalDivisor_eq_neg_log_valuation, neg_ne_zero]
  exact not_congr (log_eq_zero_iff_eq_one hu)
variable {R K}
lemma coeff_principalDivisor_pos_iff_valuation_lt_one (u : Additive Kˣ) (v : HeightOneSpectrum R) :
    0 < coeff ((OrderSystem.ofDedekindDomain R K).principalDivisor u) v ↔
      v.valuation K ((Additive.toMul u : Kˣ) : K) < 1 := by
  have hu : v.valuation K ((Additive.toMul u : Kˣ) : K) ≠ 0 :=
    (v.valuation K).ne_zero_iff.mpr (Units.ne_zero _)
  rw [coeff_principalDivisor_eq_neg_log_valuation, neg_pos, ← WithZero.log_one (M := ℤ),
    WithZero.log_lt_log hu one_ne_zero]
lemma isEffective_principalDivisor_of_integral {r : R} {u : Kˣ} (hu : (u : K) = algebraMap R K r) :
    IsEffective ((OrderSystem.ofDedekindDomain R K).principalDivisor (Additive.ofMul u)) := by
  rw [isEffective_iff]
  intro v
  rw [OrderSystem.coeff_principalDivisor, OrderSystem.ofDedekindDomain_ord, adicOrd_nonneg_iff]
  simp only [toMul_ofMul, hu]
  exact v.valuation_le_one r
lemma coeff_principalDivisor_pos_iff_mem {r : R} {u : Kˣ} (hu : (u : K) = algebraMap R K r)
    (v : HeightOneSpectrum R) :
    0 < coeff ((OrderSystem.ofDedekindDomain R K).principalDivisor (Additive.ofMul u)) v ↔
      r ∈ v.asIdeal := by
  rw [coeff_principalDivisor_pos_iff_valuation_lt_one]
  simp only [toMul_ofMul, hu]
  exact v.valuation_lt_one_iff_mem r
lemma mem_support_principalDivisor_of_integral_iff_mem_asIdeal {r : R} {u : Kˣ}
    (hu : (u : K) = algebraMap R K r) (v : HeightOneSpectrum R) :
    v ∈ ((OrderSystem.ofDedekindDomain R K).principalDivisor (Additive.ofMul u)).support ↔
      r ∈ v.asIdeal := by
  rw [WeilDivisor.mem_support_iff]
  constructor
  · intro hv
    rw [← coeff_principalDivisor_pos_iff_mem hu v]
    exact lt_of_le_of_ne
      ((isEffective_iff _).mp (isEffective_principalDivisor_of_integral hu) v) (Ne.symm hv)
  · intro hv
    exact ne_of_gt ((coeff_principalDivisor_pos_iff_mem hu v).mpr hv)
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.Basic
section
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
noncomputable def fractionalIdealDivisor :
    Additive (FractionalIdeal R⁰ K)ˣ →+ WeilDivisor (HeightOneSpectrum R) where
  toFun I := Finsupp.ofSupportFinite
    (fun v => FractionalIdeal.count K v (Units.val (Additive.toMul I)))
    (by
      simpa only [Function.support] using Filter.eventually_cofinite.mp
        (FractionalIdeal.finite_factors (Units.val (Additive.toMul I))))
  map_zero' := by
    apply Finsupp.ext
    intro v
    rw [Finsupp.ofSupportFinite_coe]
    simp only [toMul_zero, Units.val_one, Finsupp.coe_zero, Pi.zero_apply]
    exact FractionalIdeal.count_one K v
  map_add' I J := by
    apply Finsupp.ext
    intro v
    rw [Finsupp.add_apply, Finsupp.ofSupportFinite_coe, Finsupp.ofSupportFinite_coe,
      Finsupp.ofSupportFinite_coe]
    simp only [toMul_add, Units.val_mul]
    exact FractionalIdeal.count_mul K v (Units.ne_zero _) (Units.ne_zero _)
@[simp]
lemma coeff_fractionalIdealDivisor (I : Additive (FractionalIdeal R⁰ K)ˣ)
    (v : HeightOneSpectrum R) :
    coeff (fractionalIdealDivisor R K I) v =
      FractionalIdeal.count K v (Units.val (Additive.toMul I)) := by
  simp only [fractionalIdealDivisor, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff,
    Finsupp.ofSupportFinite_coe]
lemma fractionalIdealDivisor_injective :
    Function.Injective (fractionalIdealDivisor R K) := by
  intro I J h
  have hcount : ∀ v, FractionalIdeal.count K v (Units.val (Additive.toMul I)) =
      FractionalIdeal.count K v (Units.val (Additive.toMul J)) := by
    intro v
    have hv := congrArg (fun D => coeff D v) h
    simpa only [coeff_fractionalIdealDivisor] using hv
  have key : Units.val (Additive.toMul I) = Units.val (Additive.toMul J) := by
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K
          (Units.ne_zero (Additive.toMul I)),
        ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K
          (Units.ne_zero (Additive.toMul J))]
    exact finprod_congr fun v => by rw [hcount v]
  exact Additive.toMul.injective (Units.ext key)
lemma units_eq_of_forall_count_eq {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v : HeightOneSpectrum R, FractionalIdeal.count K v (I : FractionalIdeal R⁰ K) =
      FractionalIdeal.count K v (J : FractionalIdeal R⁰ K)) :
    I = J :=
  Additive.ofMul.injective <| fractionalIdealDivisor_injective R K <| by
    refine WeilDivisor.ext fun v => ?_
    rw [coeff_fractionalIdealDivisor, coeff_fractionalIdealDivisor]
    exact h v
lemma prod_asIdeal_zpow_ne_zero (D : WeilDivisor (HeightOneSpectrum R)) :
    (D.prod fun v e => (v.asIdeal : FractionalIdeal R⁰ K) ^ e) ≠ 0 := by
  rw [Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun v _ =>
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
lemma fractionalIdealDivisor_surjective :
    Function.Surjective (fractionalIdealDivisor R K) := by
  intro D
  refine ⟨Additive.ofMul (Units.mk0 (D.prod fun v e => (v.asIdeal : FractionalIdeal R⁰ K) ^ e)
    (prod_asIdeal_zpow_ne_zero R K D)), ?_⟩
  refine WeilDivisor.ext fun v => ?_
  rw [coeff_fractionalIdealDivisor]
  simp only [toMul_ofMul, Units.val_mk0]
  rw [FractionalIdeal.count_finsuppProd]
  rfl
noncomputable def fractionalIdealDivisorAddEquiv :
    Additive (FractionalIdeal R⁰ K)ˣ ≃+ WeilDivisor (HeightOneSpectrum R) :=
  AddEquiv.ofBijective (fractionalIdealDivisor R K)
    ⟨fractionalIdealDivisor_injective R K, fractionalIdealDivisor_surjective R K⟩
@[simp]
lemma fractionalIdealDivisorAddEquiv_apply (I : Additive (FractionalIdeal R⁰ K)ˣ) :
    fractionalIdealDivisorAddEquiv R K I = fractionalIdealDivisor R K I := by
  rfl
@[simp]
lemma fractionalIdealDivisorAddEquiv_symm_apply (D : WeilDivisor (HeightOneSpectrum R)) :
    (fractionalIdealDivisorAddEquiv R K).symm D =
      Additive.ofMul (Units.mk0 (D.prod fun v e => (v.asIdeal : FractionalIdeal R⁰ K) ^ e)
        (prod_asIdeal_zpow_ne_zero R K D)) := by
  rw [AddEquiv.symm_apply_eq, fractionalIdealDivisorAddEquiv_apply]
  refine WeilDivisor.ext fun v => ?_
  rw [coeff_fractionalIdealDivisor]
  simp only [toMul_ofMul, Units.val_mk0]
  rw [FractionalIdeal.count_finsuppProd]
  rfl
variable {R K}
@[simp]
lemma fractionalIdealDivisor_toPrincipalIdeal (x : Kˣ) :
    fractionalIdealDivisor R K (Additive.ofMul (toPrincipalIdeal R K x)) =
      (OrderSystem.ofDedekindDomain R K).principalDivisor (Additive.ofMul x) := by
  refine WeilDivisor.ext fun v => ?_
  rw [coeff_fractionalIdealDivisor, coeff_principalDivisor_eq_fractionalIdeal_count]
  simp only [toMul_ofMul]
lemma fractionalIdealDivisorAddEquiv_toPrincipalIdeal (x : Kˣ) :
    fractionalIdealDivisorAddEquiv R K (Additive.ofMul (toPrincipalIdeal R K x)) =
      (OrderSystem.ofDedekindDomain R K).principalDivisor (Additive.ofMul x) :=
  fractionalIdealDivisor_toPrincipalIdeal x
@[simp]
lemma fractionalIdealDivisor_asIdeal (v : HeightOneSpectrum R) :
    fractionalIdealDivisor R K
        (Additive.ofMul (Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K)
          (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot))) = ofPoint v := by
  refine WeilDivisor.ext fun w => ?_
  rw [coeff_fractionalIdealDivisor]
  simp only [toMul_ofMul, Units.val_mk0]
  by_cases h : v = w
  · subst h
    rw [FractionalIdeal.count_self, coeff_ofPoint_self]
  · rw [FractionalIdeal.count_maximal_coprime K w h, coeff_ofPoint_of_ne (Ne.symm h)]
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.ClassGroup
section
section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors
namespace TauCeti
namespace AlgebraicGeometry
namespace WeilDivisor
variable (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
private lemma map_toPrincipalIdeal_range :
    AddSubgroup.map (fractionalIdealDivisorAddEquiv R K).toAddMonoidHom
        (Subgroup.toAddSubgroup (toPrincipalIdeal R K).range) =
      (OrderSystem.ofDedekindDomain R K).principalSubgroup := by
  rw [(OrderSystem.ofDedekindDomain R K).principalSubgroup_eq_range,
    ← MonoidHom.coe_toAdditive_range, AddMonoidHom.map_range]
  refine congrArg _ (AddMonoidHom.ext fun x => ?_)
  rw [OrderSystem.principalHom_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  exact fractionalIdealDivisorAddEquiv_toPrincipalIdeal (Additive.toMul x)
noncomputable def classGroupAddEquiv :
    (OrderSystem.ofDedekindDomain R K).ClassGroup ≃+ Additive (ClassGroup R) :=
  (QuotientAddGroup.congr _ _ (fractionalIdealDivisorAddEquiv R K)
      (map_toPrincipalIdeal_range R K)).symm.trans
    (MulEquiv.toAdditive (ClassGroup.equiv K)).symm
variable {R K}
@[simp]
lemma classGroupAddEquiv_divisorClass_fractionalIdealDivisor (I : (FractionalIdeal R⁰ K)ˣ) :
    classGroupAddEquiv R K
        ((OrderSystem.ofDedekindDomain R K).divisorClass
          (fractionalIdealDivisor R K (Additive.ofMul I)))
      = Additive.ofMul (ClassGroup.mk K I) := by
  erw [classGroupAddEquiv, AddEquiv.trans_apply,
    ← fractionalIdealDivisorAddEquiv_apply,
    OrderSystem.divisorClass_eq_mk']
  rw [show (QuotientAddGroup.mk' (OrderSystem.ofDedekindDomain R K).principalSubgroup)
        (fractionalIdealDivisorAddEquiv R K (Additive.ofMul I))
      = (QuotientAddGroup.congr (Subgroup.toAddSubgroup (toPrincipalIdeal R K).range)
          (OrderSystem.ofDedekindDomain R K).principalSubgroup (fractionalIdealDivisorAddEquiv R K)
          (map_toPrincipalIdeal_range R K)) (QuotientAddGroup.mk' _ (Additive.ofMul I)) from rfl,
    AddEquiv.symm_apply_apply]
  change (MulEquiv.toAdditive (ClassGroup.equiv K)).symm
      (Additive.ofMul (QuotientGroup.mk' (toPrincipalIdeal R K).range I)) = _
  rw [MulEquiv.toAdditive_apply_symm_apply]
  change Additive.ofMul
      ((ClassGroup.equiv K).symm (QuotientGroup.mk' (toPrincipalIdeal R K).range I))
      = Additive.ofMul (ClassGroup.mk K I)
  congr 1
@[simp]
lemma classGroupAddEquiv_symm_ofMul_mk (I : (FractionalIdeal R⁰ K)ˣ) :
    (classGroupAddEquiv R K).symm (Additive.ofMul (ClassGroup.mk K I)) =
      (OrderSystem.ofDedekindDomain R K).divisorClass
        (fractionalIdealDivisor R K (Additive.ofMul I)) :=
  (classGroupAddEquiv R K).symm_apply_eq.mpr
    (classGroupAddEquiv_divisorClass_fractionalIdealDivisor I).symm
lemma classGroupAddEquiv_divisorClass (D : WeilDivisor (HeightOneSpectrum R)) :
    classGroupAddEquiv R K ((OrderSystem.ofDedekindDomain R K).divisorClass D) =
      Additive.ofMul (ClassGroup.mk K (Additive.toMul
        ((fractionalIdealDivisorAddEquiv R K).symm D))) := by
  have hD : fractionalIdealDivisor R K
      (Additive.ofMul (Additive.toMul ((fractionalIdealDivisorAddEquiv R K).symm D))) = D := by
    rw [ofMul_toMul, ← fractionalIdealDivisorAddEquiv_apply, AddEquiv.apply_symm_apply]
  conv_lhs => rw [← hD]
  rw [classGroupAddEquiv_divisorClass_fractionalIdealDivisor]
lemma classGroupAddEquiv_divisorClass_ofPoint (v : HeightOneSpectrum R) :
    classGroupAddEquiv R K ((OrderSystem.ofDedekindDomain R K).divisorClass (ofPoint v)) =
      Additive.ofMul v.classGroupMk := by
  rw [← fractionalIdealDivisor_asIdeal (K := K) v,
    classGroupAddEquiv_divisorClass_fractionalIdealDivisor, v.classGroupMk_eq_mk K]
end WeilDivisor
end AlgebraicGeometry
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Divisor.AffineModel
section
section
open IsDedekindDomain
namespace TauCeti
open AlgebraicGeometry AlgebraicGeometry.WeilDivisor
namespace Divisor
universe u v w
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {R : Type w} [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra R F]
  [IsScalarTower k R F] [IsFractionRing R F]
variable (R) in
noncomputable def restrict : Divisor k F →+ WeilDivisor (HeightOneSpectrum R) :=
  WeilDivisor.pullback (Place.ofPrime_injective (R := R) k F)
@[simp]
theorem coeff_restrict (D : Divisor k F) (𝔭 : HeightOneSpectrum R) :
    (restrict R D).coeff 𝔭 = D.coeff (Place.ofPrime k F 𝔭) :=
  WeilDivisor.coeff_pullback _ D 𝔭
@[simp]
theorem restrict_pushforward (D : WeilDivisor (HeightOneSpectrum R)) :
    restrict R (WeilDivisor.pushforward (Place.ofPrime k F) D) = D :=
  WeilDivisor.pullback_pushforward _ D
theorem restrict_surjective : Function.Surjective (restrict (k := k) (F := F) R) :=
  fun D => ⟨WeilDivisor.pushforward (Place.ofPrime k F) D, restrict_pushforward D⟩
@[simp]
theorem restrict_ofPoint_ofPrime (𝔭 : HeightOneSpectrum R) :
    restrict R (WeilDivisor.ofPoint (Place.ofPrime k F 𝔭)) = WeilDivisor.ofPoint 𝔭 :=
  WeilDivisor.pullback_ofPoint _ 𝔭
theorem restrict_ofPoint_of_exists_notMem_integers {P : Place k F}
    (hP : ∃ r : R, algebraMap R F r ∉ P.integers) :
    restrict R (WeilDivisor.ofPoint P) = 0 := by
  refine WeilDivisor.pullback_ofPoint_of_notMem_range _ ?_
  rw [← Set.mem_compl_iff, Place.compl_range_ofPrime k F R]
  exact hP
@[simp]
theorem restrict_principal (hF : IsFunctionField k F) (z : Fˣ) :
    restrict R (principal hF z) =
      (WeilDivisor.OrderSystem.ofDedekindDomain R F).principalDivisor (Additive.ofMul z) :=
  WeilDivisor.ext fun 𝔭 => by
    rw [coeff_restrict, coeff_principal, WeilDivisor.OrderSystem.coeff_principalDivisor,
      WeilDivisor.OrderSystem.ofDedekindDomain_ord, WeilDivisor.adicOrd_ofMul, Place.ord_def,
      Place.valuation_ofPrime]
theorem restrict_principalDivisor (hF : IsFunctionField k F) (z : Additive Fˣ) :
    restrict R ((Place.orderSystem hF).principalDivisor z) =
      (WeilDivisor.OrderSystem.ofDedekindDomain R F).principalDivisor z := by
  rw [Divisor.principalDivisor_eq hF, restrict_principal, ofMul_toMul]
variable (R) in
noncomputable def classGroupHom (hF : IsFunctionField k F) :
    (Place.orderSystem hF).ClassGroup →+ Additive (ClassGroup R) :=
  WeilDivisor.OrderSystem.ClassGroup.lift _
    (((WeilDivisor.classGroupAddEquiv R F).toAddMonoidHom.comp
        (WeilDivisor.OrderSystem.ofDedekindDomain R F).divisorClass).comp
      (restrict (k := k) (F := F) R))
    fun z => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [restrict_principalDivisor hF,
        WeilDivisor.OrderSystem.divisorClass_principalDivisor, map_zero]
@[simp]
theorem classGroupHom_divisorClass (hF : IsFunctionField k F) (D : Divisor k F) :
    classGroupHom R hF ((Place.orderSystem hF).divisorClass D) =
      WeilDivisor.classGroupAddEquiv R F
        ((WeilDivisor.OrderSystem.ofDedekindDomain R F).divisorClass (restrict R D)) :=
  WeilDivisor.OrderSystem.ClassGroup.lift_divisorClass _ _ _ D
theorem classGroupHom_divisorClass_ofPoint_ofPrime (hF : IsFunctionField k F)
    (𝔭 : HeightOneSpectrum R) :
    classGroupHom R hF
        ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint (Place.ofPrime k F 𝔭))) =
      Additive.ofMul 𝔭.classGroupMk := by
  rw [classGroupHom_divisorClass, restrict_ofPoint_ofPrime,
    WeilDivisor.classGroupAddEquiv_divisorClass_ofPoint]
theorem classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers (hF : IsFunctionField k F)
    {P : Place k F} (hP : ∃ r : R, algebraMap R F r ∉ P.integers) :
    classGroupHom R hF ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P)) = 0 := by
  rw [classGroupHom_divisorClass, restrict_ofPoint_of_exists_notMem_integers hP, map_zero,
    map_zero]
theorem classGroupHom_surjective (hF : IsFunctionField k F) :
    Function.Surjective (classGroupHom R hF) := by
  intro x
  obtain ⟨D, hD⟩ := (WeilDivisor.OrderSystem.ofDedekindDomain R F).divisorClass_surjective
    ((WeilDivisor.classGroupAddEquiv R F).symm x)
  refine ⟨(Place.orderSystem hF).divisorClass (WeilDivisor.pushforward (Place.ofPrime k F) D), ?_⟩
  rw [classGroupHom_divisorClass, restrict_pushforward, hD, AddEquiv.apply_symm_apply]
private theorem mem_closure_of_restrict_eq_zero {D : Divisor k F} (hD : restrict R D = 0) :
    D ∈ AddSubgroup.closure
      (WeilDivisor.ofPoint '' {P : Place k F | ∃ r : R, algebraMap R F r ∉ P.integers}) := by
  rw [← Place.compl_range_ofPrime k F R]
  refine WeilDivisor.mem_closure_ofPoint_image_of_support_subset fun P hP hmem => ?_
  obtain ⟨𝔭, rfl⟩ := hmem
  exact (WeilDivisor.mem_support_iff.mp hP) (by rw [← coeff_restrict, hD, WeilDivisor.coeff_zero])
variable (R) in
theorem ker_classGroupHom (hF : IsFunctionField k F) :
    (classGroupHom R hF).ker =
      AddSubgroup.closure ((Place.orderSystem hF).divisorClass ''
        (WeilDivisor.ofPoint '' {P : Place k F | ∃ r : R, algebraMap R F r ∉ P.integers})) := by
  refine le_antisymm ?_ ?_
  · rintro c hc
    obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
    rw [AddMonoidHom.mem_ker, classGroupHom_divisorClass,
      AddEquiv.map_eq_zero_iff, WeilDivisor.OrderSystem.divisorClass_eq_zero_iff] at hc
    obtain ⟨u, hu⟩ := (WeilDivisor.OrderSystem.ofDedekindDomain R F).mem_principalSubgroup.mp hc
    have hzero : restrict R (D - principal hF (Additive.toMul u)) = 0 := by
      rw [map_sub, restrict_principal, ofMul_toMul, hu, sub_self]
    rw [← AddMonoidHom.map_closure]
    refine ⟨D - principal hF (Additive.toMul u), mem_closure_of_restrict_eq_zero hzero, ?_⟩
    rw [map_sub, sub_eq_self, ← Divisor.principalDivisor_eq hF,
      WeilDivisor.OrderSystem.divisorClass_principalDivisor]
  · rw [AddSubgroup.closure_le]
    rintro c ⟨-, ⟨P, hP, rfl⟩, rfl⟩
    exact classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers hF hP
variable (R) in
theorem exists_degreeClass_mem_Ico_and_classGroupHom_eq (hF : IsFunctionField k F)
    {P : Place k F} (hP : ∃ r : R, algebraMap R F r ∉ P.integers)
    (x : Additive (ClassGroup R)) :
    ∃ c, degreeClass hF c ∈ Set.Ico (0 : ℤ) (P.degree : ℤ) ∧ classGroupHom R hF c = x := by
  obtain ⟨c, hc⟩ := classGroupHom_surjective (R := R) hF x
  have hd : (0 : ℤ) < (P.degree : ℤ) := by
    exact_mod_cast P.one_le_degree_of_isFunctionField hF
  set c' := c - (degreeClass hF c / (P.degree : ℤ)) •
    (Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P) with hc'
  have hmod : degreeClass hF c' = degreeClass hF c % (P.degree : ℤ) := by
    rw [hc', map_sub, map_zsmul, degreeClass_divisorClass, degree_ofPoint, smul_eq_mul]
    exact (eq_sub_of_add_eq (Int.emod_add_ediv_mul _ _)).symm
  refine ⟨c', ⟨?_, ?_⟩, ?_⟩
  · rw [hmod]
    exact Int.emod_nonneg _ hd.ne'
  · rw [hmod]
    exact Int.emod_lt_of_pos _ hd
  · rw [hc', map_sub, map_zsmul,
      classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers hF hP, smul_zero, sub_zero, hc]
variable (R) in
theorem exists_degreeClass_eq_zero_and_classGroupHom_eq (hF : IsFunctionField k F)
    {P : Place k F} (hP : ∃ r : R, algebraMap R F r ∉ P.integers) (hdeg : P.degree = 1)
    (x : Additive (ClassGroup R)) :
    ∃ c, degreeClass hF c = 0 ∧ classGroupHom R hF c = x := by
  obtain ⟨c, hc, hcx⟩ := exists_degreeClass_mem_Ico_and_classGroupHom_eq R hF hP x
  rw [hdeg, Nat.cast_one] at hc
  exact ⟨c, by have := Set.mem_Ico.mp hc; omega, hcx⟩
variable (R) in
theorem classGroupHom_comp_subtype_surjective (hF : IsFunctionField k F) {P : Place k F}
    (hP : ∃ r : R, algebraMap R F r ∉ P.integers) (hdeg : P.degree = 1) :
    Function.Surjective ((classGroupHom R hF).comp (degreeClass hF).ker.subtype) := fun x ↦ by
  obtain ⟨c, hc, hcx⟩ := exists_degreeClass_eq_zero_and_classGroupHom_eq R hF hP hdeg x
  exact ⟨⟨c, AddMonoidHom.mem_ker.mpr hc⟩, by simpa using hcx⟩
section UniqueInfinitePlace
variable (R) (hF : IsFunctionField k F) {P : Place k F}
  (hP : {Q : Place k F | ∃ r : R, algebraMap R F r ∉ Q.integers} = {P})
include hF hP
theorem ker_classGroupHom_of_eq_singleton :
    (classGroupHom R hF).ker =
      AddSubgroup.closure {(Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P)} := by
  rw [ker_classGroupHom R hF, hP]
  rw [Set.image_singleton, Set.image_singleton]
theorem classGroupHom_divisorClass_ofPoint_of_eq_singleton :
    classGroupHom R hF ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P)) = 0 :=
  classGroupHom_divisorClass_ofPoint_of_exists_notMem_integers hF
    (show P ∈ {Q : Place k F | ∃ r : R, algebraMap R F r ∉ Q.integers} by
      rw [hP]; exact Set.mem_singleton P)
variable (hdeg : P.degree = 1)
include hdeg
theorem eq_zero_of_classGroupHom_eq_zero_of_degreeClass_eq_zero
    {c : (Place.orderSystem hF).ClassGroup} (hc : degreeClass hF c = 0)
    (h : classGroupHom R hF c = 0) : c = 0 := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_closure_singleton.mp
    (by rw [← ker_classGroupHom_of_eq_singleton R hF hP]; exact h)
  rw [← hn, map_zsmul, degreeClass_divisorClass, degree_ofPoint, hdeg, Nat.cast_one,
    smul_eq_mul, mul_one] at hc
  rw [← hn, hc, zero_zsmul]
noncomputable def degreeZeroClassGroupEquiv :
    (degreeClass hF).ker ≃+ Additive (ClassGroup R) :=
  AddEquiv.ofBijective ((classGroupHom R hF).comp (degreeClass hF).ker.subtype)
    ⟨by
        rw [injective_iff_map_eq_zero]
        rintro ⟨c, hc⟩ h
        exact Subtype.ext (eq_zero_of_classGroupHom_eq_zero_of_degreeClass_eq_zero R hF hP hdeg
          (AddMonoidHom.mem_ker.mp hc) (by simpa using h)),
      classGroupHom_comp_subtype_surjective R hF ((Set.ext_iff.mp hP P).mpr rfl) hdeg⟩
@[simp]
theorem degreeZeroClassGroupEquiv_apply (c : (degreeClass hF).ker) :
    degreeZeroClassGroupEquiv R hF hP hdeg c = classGroupHom R hF c := (rfl)
end UniqueInfinitePlace
end Divisor
end TauCeti
end
end

-- TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
section
section
open IntermediateField Polynomial
namespace TauCeti
namespace Place
universe u v
variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
private theorem finite_setOf_natDegree_le [Finite k] (r : ℕ) :
    {p : k[X] | p.natDegree ≤ r}.Finite := by
  have hfin : Finite (Polynomial.degreeLT k (r + 1)) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv k (r + 1)).toEquiv.symm
  refine Set.Finite.subset (Set.toFinite (Polynomial.degreeLT k (r + 1) : Set k[X])) ?_
  intro p hp
  refine Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt Polynomial.degree_le_natDegree ?_)
  exact_mod_cast Nat.lt_succ_of_le hp
theorem finite_setOf_degree_le_ratFunc (k : Type u) [Field k] [Finite k] (r : ℕ) :
    {P : Place k (RatFunc k) | P.degree ≤ r}.Finite := by
  have hmonic : {q : {q : k[X] // q.Monic ∧ Irreducible q} | (q : k[X]).natDegree ≤ r}.Finite :=
    (finite_setOf_natDegree_le r).preimage Subtype.val_injective.injOn
  have hopt : {o : Option {q : k[X] // q.Monic ∧ Irreducible q} |
      (ratFuncEquivMonicIrreducible k o).degree ≤ r}.Finite := by
    refine Set.Finite.subset ((hmonic.image some).insert none) ?_
    rintro (_ | q) ho
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨q, by simpa using ho, rfl⟩
  refine (hopt.image (ratFuncEquivMonicIrreducible k)).subset fun P hP ↦ ?_
  exact ⟨(ratFuncEquivMonicIrreducible k).symm P, by simpa using hP, by simp⟩
private theorem finite_setOf_degree_le_of_tower {K : Type*} [Field K] [Algebra k K]
    [Algebra K F] [IsScalarTower k K F] [FiniteDimensional K F] (r : ℕ)
    (hK : {P : Place k K | P.degree ≤ r}.Finite) :
    {P : Place k F | P.degree ≤ r}.Finite := by
  refine (hK.biUnion fun P _ ↦ finite_setOf_restrict_eq k K P).subset fun P hP ↦ ?_
  exact Set.mem_biUnion (le_trans (degree_restrict_le k K P) hP) rfl
theorem finite_setOf_degree_le (hF : IsFunctionField k F) [Finite k] (r : ℕ) :
    {P : Place k F | P.degree ≤ r}.Finite := by
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  let e := RatFunc.algEquivOfTranscendental x hx
  let : Algebra (RatFunc k) k⟮x⟯ := e.toRingEquiv.toRingHom.toAlgebra
  let _ := ratFuncAlgebraOfTranscendental hx
  have : IsScalarTower (RatFunc k) k⟮x⟯ F := .of_algebraMap_eq fun r ↦ by
    rw [algebraMap_ratFuncAlgebraOfTranscendental_apply]
    rfl
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have : Module.Finite (RatFunc k) k⟮x⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) k⟮x⟯) e.surjective
  have : FiniteDimensional (RatFunc k) F := Module.Finite.trans k⟮x⟯ F
  exact finite_setOf_degree_le_of_tower r (finite_setOf_degree_le_ratFunc k r)
end Place
end TauCeti
end
end
