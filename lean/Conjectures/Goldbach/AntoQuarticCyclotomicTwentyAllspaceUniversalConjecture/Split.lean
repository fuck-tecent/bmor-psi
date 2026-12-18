import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part031
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Base
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Principal

/- Adapted from @zhengjieji, Seven, Part010 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Conductor 20 has four pairs of conjugate places indexed by the powers of 3.
   For reduction of a primitive root we use the cyclotomic polynomial in the residue field. -/

-- SplitPrimes
section
open scoped BigOperators Topology NumberField
open Filter

namespace Twenty
noncomputable section

/-- Every rational prime in the progression, above twenty, admits a
residue field of that prime cardinality. -/
theorem exists_split_prime_twenty {F : Type*} [Field F] [NumberField F]
    [IsCyclotomicExtension {20} ℚ F] {p : ℕ}
    (hp : p.Prime) (hmod : p ≡ 1 [MOD 20]) (hp20 : 20 < p) :
    ∃ P : Ideal (𝓞 F), P.IsMaximal ∧ Ideal.absNorm P = p := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hpi := Nat.prime_iff_prime_int.mp hp
  let : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hpi.ne_zero).mpr hpi).isMaximal
      (Ideal.span_singleton_eq_bot.not.mpr hpi.ne_zero)
  obtain ⟨P, hP, hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have hcast : (p : ZMod 20) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff p 1 20).mpr hmod
  have hnd : ¬ p ∣ 20 := fun h => (not_le_of_gt hp20) (Nat.le_of_dvd (by decide) h)
  refine ⟨P, hP, ?_⟩
  rw [← Ideal.pow_inertiaDeg p P,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p F P hnd, hcast, orderOf_one, pow_one]

/-- The auxiliary rational primes can be chosen with arbitrarily large
reciprocal mass. All of the designated non-torsion units simultaneously
have large order in every chosen residue field. -/
theorem exists_large_unit_order_twenty
    (U : Finset (𝓞 (CyclotomicField 20 ℚ))ˣ) (hU : ∀ u ∈ U, ¬ IsOfFinOrder u)
    (M N : ℕ) (B : ℝ) :
    ∃ D : Finset ℕ, B < (∑ p ∈ D, 1 / ((p : ℝ) - 1)) ∧
      ∀ p ∈ D, p.Prime ∧ p ≡ 1 [MOD 20] ∧ N < p ∧
        ∃ P : Ideal (𝓞 (CyclotomicField 20 ℚ)), P.IsMaximal ∧ Ideal.absNorm P = p ∧
          ∀ u ∈ U, M < orderOf (Units.map (Ideal.Quotient.mk P).toMonoidHom u) := by
  let : IsCyclotomicExtension {20} ℚ (CyclotomicField 20 ℚ) :=
    CyclotomicField.isCyclotomicExtension 20 ℚ
  let C := ∑ u ∈ U, Seven.unitOrderCutoff u M
  obtain ⟨D, hD, hB⟩ := Seven.exists_prime_ap_reciprocal
    (show Nat.Coprime 1 20 by decide) (20 + N + C) B
  refine ⟨D, hB, ?_⟩
  intro p hp
  obtain ⟨hprime, hmod, hgt⟩ := hD p hp
  obtain ⟨P, hP, hn⟩ := exists_split_prime_twenty (F := CyclotomicField 20 ℚ)
    hprime hmod (by omega)
  refine ⟨hprime, hmod, by omega, P, hP, hn, ?_⟩
  intro u hu
  apply Seven.orderOf_reduction_gt (hU u hu)
  rw [hn]
  have hle : Seven.unitOrderCutoff u M ≤ C :=
    Finset.single_le_sum (f := fun v => Seven.unitOrderCutoff v M) (fun _ _ => Nat.zero_le _) hu
  omega

private theorem coordinate_of_ideal {F : Type*} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 F)) (hP : Ideal.absNorm P = p) :
    ∃ φ : 𝓞 F →+* ZMod p,
      (∀ x : 𝓞 F, x ≠ 0 → Ideal.absNorm (Ideal.span {x}) < p → φ x ≠ 0) ∧
      ∀ u : (𝓞 F)ˣ, orderOf (Units.map φ.toMonoidHom u) =
        orderOf (Units.map (Ideal.Quotient.mk P).toMonoidHom u) := by
  let : Finite (𝓞 F ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (hP ▸ hp.ne_zero)
  let : Fintype (𝓞 F ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 F ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card]
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hP
  let e := (ZMod.ringEquivOfPrime _ hp hcard).symm
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk P), ?_, ?_⟩
  · intro x hx hlt h
    have hmem : x ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp
      (e.injective (h.trans (map_zero e).symm))
    have hpos : 0 < Ideal.absNorm (Ideal.span {x}) :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (Ideal.span_singleton_eq_bot.not.mpr hx))
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    exact (not_le_of_gt hlt) (hP ▸ Nat.le_of_dvd hpos hdvd)
  · intro u
    exact orderOf_injective (Units.map e.toRingHom.toMonoidHom)
      (Units.map_injective e.injective) (Units.map (Ideal.Quotient.mk P).toMonoidHom u)

/-- Construct simultaneous prime-field coordinates. They avoid every
specified nonzero element, and their unit orders exceed the threshold. -/
theorem exists_auxiliary_coordinates_twenty
    (U : Finset (𝓞 (CyclotomicField 20 ℚ))ˣ) (hU : ∀ u ∈ U, ¬ IsOfFinOrder u)
    (W : Finset (𝓞 (CyclotomicField 20 ℚ))) (hW : ∀ x ∈ W, x ≠ 0)
    (M N : ℕ) (B : ℝ) :
    ∃ D : Finset ℕ, B < (∑ p ∈ D, 1 / ((p : ℝ) - 1)) ∧
      (∀ p ∈ D, p.Prime ∧ p ≡ 1 [MOD 20] ∧ N < p) ∧
      ∃ φ : ∀ p : D, 𝓞 (CyclotomicField 20 ℚ) →+* ZMod p.val,
        Function.Surjective (fun x => fun p : D => φ p x) ∧
        (∀ p : D, ∀ x ∈ W, φ p x ≠ 0) ∧
        ∀ p : D, ∀ u ∈ U, M < orderOf (Units.map (φ p).toMonoidHom u) := by
  let C := ∑ x ∈ W, Ideal.absNorm (Ideal.span {x})
  obtain ⟨D, hB, hD⟩ := exists_large_unit_order_twenty U hU M (N + C) B
  have hcoord (p : D) : ∃ φ : 𝓞 (CyclotomicField 20 ℚ) →+* ZMod p.val,
      (∀ x ∈ W, φ x ≠ 0) ∧ ∀ u ∈ U, M < orderOf (Units.map φ.toMonoidHom u) := by
    obtain ⟨hp, _, hN, P, _, hn, horder⟩ := hD p.val p.property
    obtain ⟨φ, hφ, hφord⟩ := coordinate_of_ideal hp P hn
    refine ⟨φ, ?_, ?_⟩
    · intro x hx
      apply hφ x (hW x hx)
      have hle : Ideal.absNorm (Ideal.span {x}) ≤ C :=
        Finset.single_le_sum (f := fun y => Ideal.absNorm (Ideal.span {y}))
          (fun _ _ => Nat.zero_le _) hx
      exact lt_of_le_of_lt (hle.trans (Nat.le_add_left C N)) hN
    · intro u hu
      rw [hφord]
      exact horder u hu
  choose φ hφ ho using hcoord
  refine ⟨D, hB, ?_, φ, Seven.prime_coordinates_surjective (fun p hp => (hD p hp).1) φ, hφ, ho⟩
  intro p hp
  obtain ⟨h, hm, hN, _⟩ := hD p hp
  exact ⟨h, hm, lt_of_le_of_lt (Nat.le_add_right N C) hN⟩

end
end Twenty
end

-- ConeUnits
section
open NumberField NumberField.IsCMField
open scoped BigOperators
namespace Twenty
noncomputable section

private theorem twentyCM : IsCMField K := by
  let : IsCyclotomicExtension {20} ℚ K := CyclotomicField.isCyclotomicExtension 20 ℚ
  exact IsCyclotomicExtension.Rat.isCMField K (S := {20}) ⟨20, by simp, by decide⟩

local instance : IsCMField K := twentyCM

/-- Complex conjugation in the integral model. -/
def starO : O ≃+* O := (ringOfIntegersComplexConj K).toRingEquiv

theorem starO_involutive : Function.Involutive starO := by
  intro x
  apply RingOfIntegers.ext
  exact complexConj_apply_apply K x

theorem starO_at_place (σ : K →+* ℂ) (x : O) :
    σ (starO x : K) = starRingEnd ℂ (σ (x : K)) :=
  complexEmbedding_complexConj K σ x

/-- The real units congruent to one at the fixed level. -/
def coneE (W : Ideal O) : Subgroup Oˣ :=
  realUnits K ⊓ (Units.map (Ideal.Quotient.mk W).toMonoidHom).ker

theorem coneE_finiteIndex (W : Ideal O) (hW : W ≠ ⊥) : (coneE W).FiniteIndex := by
  let : Finite (O ⧸ W) := (Ideal.absNorm_ne_zero_iff W).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr hW)
  unfold coneE
  rw [← unitsMulComplexConjInv_ker]
  infer_instance

theorem coneE_mem (W : Ideal O) (u : Oˣ) :
    u ∈ coneE W ↔ starO (u : O) = (u : O) ∧ Ideal.Quotient.mk W (u : O) = 1 := by
  rw [coneE, Subgroup.mem_inf, ← unitsComplexConj_eq_self_iff, MonoidHom.mem_ker,
    Units.ext_iff, Units.ext_iff]
  rfl

theorem coneE_conjugate_coordinates {R : Type*} [CommRing R] (φ : O →+* R)
    {W : Ideal O} {u : Oˣ} (hu : u ∈ coneE W) :
    φ (starO (u : O)) = φ (u : O) :=
  congrArg φ ((coneE_mem W u).mp hu).1

section Event

variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)]

/-- Equality on a conjugate pair after dividing by z. The cross-product
form avoids divisions and is valid on all representatives. -/
def coneEvent (W : Ideal O) (b z : O) (φ : ∀ i, O →+* F i) (y : O) : Prop :=
  Ideal.Quotient.mk W y = Ideal.Quotient.mk W b ∧
    ∀ i, φ i y ≠ 0 ∧ φ i (starO y) ≠ 0 ∧
      φ i y * φ i (starO z) = φ i (starO y) * φ i z

theorem coneEvent_mul {W : Ideal O} {u : Oˣ} (hu : u ∈ coneE W)
    (b z : O) (φ : ∀ i, O →+* F i) (y : O) :
    coneEvent W b z φ ((u : O) * y) ↔ coneEvent W b z φ y := by
  obtain ⟨hs, hw⟩ := (coneE_mem _ _).mp hu
  unfold coneEvent
  rw [map_mul, hw, one_mul]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  have hne := (u.isUnit.map (φ i)).ne_zero
  rw [map_mul starO, hs, map_mul, map_mul, mul_assoc, mul_assoc, mul_right_inj' hne]
  simp only [ne_eq, mul_eq_zero, hne, false_or]

end Event

open scoped nonZeroDivisors
open NumberField.mixedEmbedding.fundamentalCone

abbrev ConeIdeal := {I : (Ideal O)⁰ // Submodule.IsPrincipal I.val}
abbrev ConeTorsion := NumberField.Units.torsion K

local instance coneTorsionFinite : Fintype ConeTorsion := Fintype.ofFinite _

/-- One generator for every torsion label, in the original fundamental cone. -/
def conePoint (J : ConeIdeal) (ζ : ConeTorsion) : O :=
  preimageOfMemIntegerSet ((integerSetEquiv K).symm (J,ζ))

lemma conePoint_span (J : ConeIdeal) (ζ : ConeTorsion) :
    Ideal.span {conePoint J ζ} = J.val.val := by
  have h := integerSetEquiv_apply_fst ((integerSetEquiv K).symm (J,ζ))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

lemma conePoint_mem (J : ConeIdeal) (ζ : ConeTorsion) :
    mixedEmbedding K (conePoint J ζ : K) ∈ mixedEmbedding.fundamentalCone K := by
  rw [conePoint, mixedEmbedding_preimageOfMemIntegerSet]
  exact ((integerSetEquiv K).symm (J,ζ)).property.1

lemma conePoint_absNorm (J : ConeIdeal) (ζ : ConeTorsion) :
    (Algebra.norm ℤ (conePoint J ζ)).natAbs = Ideal.absNorm J.val.val := by
  rw [← Ideal.absNorm_span_singleton, conePoint_span]

lemma conePoint_injective :
    Function.Injective (fun p : ConeIdeal × ConeTorsion => conePoint p.1 p.2) := by
  intro p q h
  apply (integerSetEquiv K).symm.injective
  apply Subtype.ext
  rw [← mixedEmbedding_preimageOfMemIntegerSet, ← mixedEmbedding_preimageOfMemIntegerSet
    ((integerSetEquiv K).symm q)]
  exact congrArg (fun x : O => mixedEmbedding K (x : K)) h

lemma conePoint_complete {x : O} (hx : mixedEmbedding K (x : K) ∈ mixedEmbedding.fundamentalCone K) :
    ∃ J ζ, conePoint J ζ = x := by
  have ht : mixedEmbedding K (x : K) ∈ integerSet K := mem_integerSet.mpr ⟨hx,x,rfl⟩
  let a : integerSet K := ⟨_,ht⟩
  refine ⟨(integerSetEquiv K a).1,(integerSetEquiv K a).2,?_⟩
  unfold conePoint
  rw [Prod.mk.eta, Equiv.symm_apply_apply]
  exact preimageOfMemIntegerSet_mixedEmbedding ht

section Count

variable {R : Type*} [CommRing R]

def coneUnitMap (φ : O →+* R) : Oˣ →* Rˣ := Units.map φ.toMonoidHom

/-- The quotient of the unit group is averaged with multiplicities, one
translation for each coset. Only the event must be constant on E. -/
theorem cone_translate_average (φ : O →+* R) (E : Subgroup Oˣ)
    [Fintype (Oˣ ⧸ E)] [Fintype (coneUnitMap φ).range] (f : R → ℝ)
    (hf : ∀ e ∈ E, ∀ a, f (a * φ e) = f a) {x y : O}
    (hg : Ideal.span {x} = Ideal.span {y}) :
    (𝔼 v : Oˣ ⧸ E, f (φ (y * (v.out : O)))) =
      𝔼 h : (coneUnitMap φ).range, f (φ x * (h.val : R)) := by
  obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp hg
  let π := coneUnitMap φ
  let F := fun a : Rˣ => f (φ x * (a : R))
  have hF (e) (he : e ∈ E) (a : Rˣ) : F (a * π e) = F a := by
    unfold F
    rw [Units.val_mul, ← mul_assoc]
    exact hf e he _
  calc
    _ = 𝔼 v : Oˣ ⧸ E, F (π u * π v.out) := by
      unfold F
      simp only [map_mul, Units.val_mul, mul_assoc]
      rfl
    _ = 𝔼 h : π.range, F (π u * (h : Rˣ)) := Seven.coset_event_average π E F hF _
    _ = _ := Fintype.expect_equiv (Equiv.mulLeft (π.rangeRestrict u)) _ _ (fun _ => rfl)

/-- Exact event count w |U/E| |aH ∩ C| / |H| for any representative x
of the underlying principal ideal. Here H is the image of all units. -/
theorem cone_translate_count (φ : O →+* R) (E : Subgroup Oˣ)
    [Fintype (Oˣ ⧸ E)] [Fintype (coneUnitMap φ).range]
    (C : Set R) [DecidablePred (· ∈ C)] (hC : ∀ e ∈ E, ∀ a, a * φ e ∈ C ↔ a ∈ C)
    (J : ConeIdeal) {x : O} (hx : Ideal.span {x} = J.val.val) :
    (∑ ζ : ConeTorsion, ∑ v : Oˣ ⧸ E,
      if φ (conePoint J ζ * (v.out : O)) ∈ C then (1 : ℝ) else 0) =
      (Fintype.card ConeTorsion : ℝ) * Fintype.card (Oˣ ⧸ E) *
        ((Finset.univ.filter fun h : (coneUnitMap φ).range => φ x * (h.val : R) ∈ C).card : ℝ) /
        Fintype.card (coneUnitMap φ).range := by
  let f := fun r : R => if r ∈ C then (1 : ℝ) else 0
  have hf : ∀ e ∈ E, ∀ a, f (a * φ e) = f a := by
    intro e he a
    simp only [f, hC e he]
  let N := (Finset.univ.filter fun h : (coneUnitMap φ).range => φ x * (h.val : R) ∈ C).card
  have hζ (ζ : ConeTorsion) :
      (∑ v : Oˣ ⧸ E, f (φ (conePoint J ζ * (v.out : O)))) =
        (Fintype.card (Oˣ ⧸ E) : ℝ) * (N / (Fintype.card (coneUnitMap φ).range : ℝ)) := by
    have ha := cone_translate_average φ E f hf (hx.trans (conePoint_span J ζ).symm)
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_eq_iff
      (by positivity : (Fintype.card (Oˣ ⧸ E) : ℝ) ≠ 0)] at ha
    rw [ha, mul_comm]
    simp only [f, N, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (∑ ζ : ConeTorsion, ∑ v : Oˣ ⧸ E, f (φ (conePoint J ζ * (v.out : O)))) = _
  simp_rw [hζ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold N
  ring

end Count

open CMGold
open scoped Classical ComplexConjugate

section Ray

variable {d : O}

/-- The event is restricted to invertible classes. -/
def rayConeCoeff [Fintype (QMod d)ˣ] (C : Set (QMod d)) (χ : QChar d) : ℂ :=
  ∑ a : (QMod d)ˣ, if (a : QMod d) ∈ C then conj (χ (a : QMod d)) else 0

lemma rayConeCoeff_one [Fintype (QMod d)ˣ] (C : Set (QMod d)) :
    rayConeCoeff C 1 =
      ((Finset.univ.filter fun a : (QMod d)ˣ => (a : QMod d) ∈ C).card : ℂ) := by
  unfold rayConeCoeff
  simp only [MulChar.one_apply (Units.isUnit _), map_one, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

lemma rayConeCoeff_bound [Fintype (QMod d)ˣ] (hd : d ≠ 0) (C : Set (QMod d)) (χ : QChar d) :
    ‖rayConeCoeff C χ‖ ≤
      ((Finset.univ.filter fun a : (QMod d)ˣ => (a : QMod d) ∈ C).card : ℝ) := by
  rw [rayConeCoeff, ← Finset.sum_filter]
  apply (norm_sum_le _ _).trans
  simp only [Complex.norm_conj, norm_qChar_apply hd, Units.isUnit, ite_true, Finset.sum_const,
    nsmul_eq_mul, mul_one, le_refl]

lemma rayCone_fourier [Fintype (QMod d)ˣ] [Fintype (QChar d)]
    (hd : d ≠ 0) (C : Set (QMod d)) (hC : ∀ a ∈ C, IsUnit a) (r : QMod d) :
    (qTotient d : ℂ) * (↑(if r ∈ C then (1 : ℝ) else 0) : ℂ) =
      ∑ χ : QChar d, rayConeCoeff C χ * χ r := by
  let s := Finset.univ.filter fun a : (QMod d)ˣ => (a : QMod d) ∈ C
  simp_rw [rayConeCoeff, ← Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [sum_qChar_unit_orthog hd]
  by_cases hr : r ∈ C
  · obtain ⟨u, rfl⟩ := hC r hr
    have hu : u ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
    rw [Finset.sum_eq_single_of_mem u hu]
    · simp [hr]
    intro a _ hau
    exact ite_eq_right (fun h => hau (Units.val_injective h.symm))
  · rw [ite_eq_right hr, Complex.ofReal_zero, mul_zero]
    symm
    exact Finset.sum_eq_zero fun a ha => ite_eq_right
      (fun h : r = (a : QMod d) => hr (h.symm ▸ (Finset.mem_filter.mp ha).2))

abbrev coneUnitImage (d : O) := (coneUnitMap (qModMk d)).range

def rayUnitTrivial (χ : QChar d) : Prop :=
  ∀ u : Oˣ, qCharEval χ (u : O) = 1

lemma rayCone_unit_average [Fintype (coneUnitImage d)] (χ : QChar d) :
    (𝔼 h : coneUnitImage d, χ (h.val : QMod d)) =
      if rayUnitTrivial χ then 1 else 0 := by
  split_ifs with hχ
  · have he (h : coneUnitImage d) : χ (h.val : QMod d) = 1 := by
      obtain ⟨u, hu⟩ := h.property
      rw [← hu]
      exact hχ u
    simp_rw [he]
    exact Fintype.expect_const _
  unfold rayUnitTrivial at hχ
  obtain ⟨u, hu⟩ := not_forall.mp hχ
  apply eq_zero_of_mul_eq_self_left hu
  rw [Finset.mul_expect]
  refine Fintype.expect_equiv (Equiv.mulLeft ((coneUnitMap (qModMk d)).rangeRestrict u))
    _ _ (fun h => ?_)
  change χ (qModMk d (u : O)) * χ (h.val : QMod d) =
    χ (↑((coneUnitMap (qModMk d) u) * h.val) : QMod d)
  rw [Units.val_mul, map_mul]
  rfl

private lemma ofReal_expect {V : Type*} [Fintype V] (f : V → ℝ) :
    (↑(𝔼 v, f v) : ℂ) = 𝔼 v, (↑(f v) : ℂ) := by
  rw [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, Fintype.expect_eq_sum_div_card]

/-- Averages over the unit transversal keep exactly the unit-trivial
characters. The formula includes noninvertible generators, with zero weight. -/
theorem cone_ray_expansion [Fintype (QMod d)ˣ] [Fintype (QChar d)]
    [Fintype (coneUnitImage d)] (hd : d ≠ 0) (E : Subgroup Oˣ)
    [Fintype (Oˣ ⧸ E)] (C : Set (QMod d))
    (hC : ∀ a ∈ C, IsUnit a) (he : ∀ e ∈ E, ∀ a, a * qModMk d e ∈ C ↔ a ∈ C)
    {x y : O} (hg : Ideal.span {x} = Ideal.span {y}) :
    (qTotient d : ℂ) *
      (↑(𝔼 v : Oˣ ⧸ E, if qModMk d (y * (v.out : O)) ∈ C then (1 : ℝ) else 0) : ℂ) =
      ∑ χ : QChar d, if rayUnitTrivial χ then rayConeCoeff C χ * qCharEval χ x else 0 := by
  let f := fun r : QMod d => if r ∈ C then (1 : ℝ) else 0
  have hf : ∀ e ∈ E, ∀ a, f (a * qModMk d e) = f a := by
    intro e h a
    simp only [f, he e h]
  have hav := cone_translate_average (qModMk d) E f hf hg
  unfold f at hav
  rw [hav, ofReal_expect, Finset.mul_expect]
  simp_rw [rayCone_fourier hd C hC]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  simp_rw [map_mul χ, ← mul_assoc]
  rw [← Finset.mul_expect, rayCone_unit_average]
  unfold qCharEval
  split_ifs <;> simp

section Weighted
variable [Fintype (QMod d)ˣ]

def rayVolume (C : Set (QMod d)) : ℕ :=
  (Finset.univ.filter fun a : (QMod d)ˣ => (a : QMod d) ∈ C).card

/-- A character nontrivial along a direction that preserves the event
has zero coefficient, including for a deleted local constraint. -/
theorem rayConeCoeff_vanish (C : Set (QMod d)) (χ : QChar d)
    (v : (QMod d)ˣ) (hχ : χ (v : QMod d) ≠ 1)
    (hC : ∀ a, (v : QMod d) * a ∈ C ↔ a ∈ C) : rayConeCoeff C χ = 0 := by
  have hv : conj (χ (v : QMod d)) ≠ 1 := by
    intro h
    exact hχ (by simpa using congrArg (starRingEnd ℂ) h)
  apply eq_zero_of_mul_eq_self_left hv
  rw [rayConeCoeff, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun a => ?_
  rw [show Equiv.mulLeft v a = v * a by rfl]
  simp only [Units.val_mul, hC, map_mul, mul_ite, mul_zero]

def coneEventMean (d : O) (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)]
    (C : Set (QMod d)) (y : O) : ℝ :=
  𝔼 v : Oˣ ⧸ E, if qModMk d (y * (v.out : O)) ∈ C then 1 else 0

/-- The aggregate estimate accepts arbitrary weights, in particular the
von Mangoldt weight restricted to prime ideals in a norm interval. -/
theorem cone_ray_sum_error [Fintype (QChar d)] [Fintype (coneUnitImage d)]
    (hd : d ≠ 0) (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] (C : Set (QMod d))
    (hC : ∀ a ∈ C, IsUnit a) (he : ∀ e ∈ E, ∀ a, a * qModMk d e ∈ C ↔ a ∈ C)
    {ι : Type*} (T : Finset ι) (w : ι → ℂ) (x y : ι → O)
    (hg : ∀ i ∈ T, Ideal.span {x i} = Ideal.span {y i})
    {err : ℝ} (herr : 0 ≤ err)
    (hχ : ∀ χ : QChar d, χ ≠ 1 → rayUnitTrivial χ → rayConeCoeff C χ ≠ 0 →
      ‖∑ i ∈ T, w i * qCharEval χ (x i)‖ ≤ err) :
    ‖(qTotient d : ℂ) * (∑ i ∈ T, w i * (coneEventMean d E C (y i) : ℂ)) -
        (rayVolume C : ℂ) * (∑ i ∈ T, w i * qCharEval (1 : QChar d) (x i))‖ ≤
      (qTotient d : ℝ) * ((rayVolume C : ℝ) * err) := by
  let term := fun χ : QChar d =>
    if rayUnitTrivial χ then rayConeCoeff C χ * ∑ i ∈ T, w i * qCharEval χ (x i) else 0
  have hsum : (qTotient d : ℂ) * (∑ i ∈ T, w i * (coneEventMean d E C (y i) : ℂ)) =
      ∑ χ : QChar d, term χ := by
    rw [Finset.mul_sum]
    have hs (i) (hi : i ∈ T) :
        (qTotient d : ℂ) * (w i * (coneEventMean d E C (y i) : ℂ)) =
        ∑ χ : QChar d, if rayUnitTrivial χ then
          rayConeCoeff C χ * (w i * qCharEval χ (x i)) else 0 := by
      rw [mul_left_comm, coneEventMean, cone_ray_expansion hd E C hC he (hg i hi), Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    unfold term
    by_cases hu : rayUnitTrivial χ
    · simp only [ite_eq_left hu, Finset.mul_sum]
    · simp only [ite_eq_right hu, Finset.sum_const_zero]
  have ht : term 1 = (rayVolume C : ℂ) * ∑ i ∈ T, w i * qCharEval (1 : QChar d) (x i) := by
    have h₁ : rayUnitTrivial (1 : QChar d) := fun u => MulChar.one_apply (u.isUnit.map (qModMk d))
    unfold term
    rw [ite_eq_left h₁, rayConeCoeff_one]
    rfl
  rw [hsum, ← ht, ← Finset.sum_erase_eq_sub (Finset.mem_univ (1 : QChar d))]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _χ ∈ Finset.univ.erase (1 : QChar d), (rayVolume C : ℝ) * err)
  · refine Finset.sum_le_sum fun χ h => ?_
    have hne := (Finset.mem_erase.mp h).1
    unfold term
    split_ifs with hu
    · by_cases hc : rayConeCoeff C χ = 0
      · rw [hc, zero_mul, norm_zero]
        positivity
      rw [norm_mul]
      exact mul_le_mul (rayConeCoeff_bound hd C χ) (hχ χ hne hu hc)
        (norm_nonneg _) (Nat.cast_nonneg _)
    · rw [norm_zero]
      positivity
  · rw [Finset.sum_const, nsmul_eq_mul, ← card_qChar_eq_qTotient hd]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)

end Weighted

end Ray

section CRT

variable {R : Type*} [CommRing R] {W : Ideal O} {d : O}

/-- The chosen half of the conjugate coordinates is encoded by a single
ring map to R, which may itself be a product of residue fields. -/
def coneCoordinates (W : Ideal O) (φ : O →+* R) : O →+* (O ⧸ W) × R × R :=
  (Ideal.Quotient.mk W).prod (φ.prod (φ.comp starO.toRingHom))

def coneCRT (φ : O →+* R)
    (hker : spanI d = RingHom.ker (coneCoordinates W φ))
    (hs : Function.Surjective (coneCoordinates W φ)) :
    QMod d ≃+* (O ⧸ W) × R × R :=
  (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hs)

lemma coneCRT_apply (φ : O →+* R)
    (hker : spanI d = RingHom.ker (coneCoordinates W φ))
    (hs : Function.Surjective (coneCoordinates W φ)) (x : O) :
    coneCRT φ hker hs (qModMk d x) = (Ideal.Quotient.mk W x, φ x, φ (starO x)) := by
  rw [coneCRT, RingEquiv.trans_apply, qModMk, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

variable (ε : QMod d ≃+* (O ⧸ W) × R × R)

def coneCRTUnits : (QMod d)ˣ ≃* (O ⧸ W)ˣ × Rˣ × Rˣ :=
  (Units.mapEquiv ε.toMulEquiv).trans
    (MulEquiv.prodUnits.trans ((MulEquiv.refl _).prodCongr MulEquiv.prodUnits))

include ε in
theorem coneCRT_card [Fintype (O ⧸ W)ˣ] [Fintype Rˣ] [Fintype (QMod d)ˣ] (hd : d ≠ 0) :
    qTotient d = Fintype.card (O ⧸ W)ˣ * Fintype.card Rˣ ^ 2 := by
  rw [← card_qMod_units_eq_qTotient hd, Fintype.card_congr (coneCRTUnits ε).toEquiv,
    Fintype.card_prod, Fintype.card_prod, sq]

def coneRays (b : (O ⧸ W)ˣ) (u v : Rˣ) : Set (QMod d) :=
  Set.range fun x : Rˣ => (↑((coneCRTUnits ε).symm (b,u*x,v*x)) : QMod d)

lemma coneRays_unit (b : (O ⧸ W)ˣ) (u v : Rˣ) : ∀ a ∈ coneRays ε b u v, IsUnit a := by
  rintro _ ⟨x,rfl⟩
  exact Units.isUnit _

theorem coneRays_volume [Fintype Rˣ] [Fintype (QMod d)ˣ] (b : (O ⧸ W)ˣ) (u v : Rˣ) :
    rayVolume (coneRays ε b u v) = Fintype.card Rˣ := by
  unfold rayVolume
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun x _ => (coneCRTUnits ε).symm (b,u*x,v*x)) ?_ ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl⟩
  · intro x _ y _ h
    have h' := (coneCRTUnits ε).symm.injective h
    exact mul_left_cancel (Prod.mk.inj (Prod.mk.inj h').2).1
  · intro a ha
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨x,Finset.mem_univ _, Units.val_injective hx⟩

private lemma coneRays_mul_right (b : (O ⧸ W)ˣ) (u v : Rˣ) {e : (QMod d)ˣ}
    {k : Rˣ} (he : coneCRTUnits ε e = (1,k,k)) {a : QMod d} (ha : a ∈ coneRays ε b u v) :
    a * (e : QMod d) ∈ coneRays ε b u v := by
  obtain ⟨x,rfl⟩ := ha
  refine ⟨x * k, ?_⟩
  rw [← Units.val_mul]
  apply congrArg Units.val
  apply (coneCRTUnits ε).injective
  rw [map_mul, he, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  simp only [Prod.mk_mul_mk, mul_one, mul_assoc]

theorem coneRays_mul (b : (O ⧸ W)ˣ) (u v : Rˣ) {e : (QMod d)ˣ}
    {k : Rˣ} (he : coneCRTUnits ε e = (1,k,k)) (a : QMod d) :
    a * (e : QMod d) ∈ coneRays ε b u v ↔ a ∈ coneRays ε b u v := by
  refine ⟨fun ha => ?_, coneRays_mul_right ε b u v he⟩
  have he' : coneCRTUnits ε e⁻¹ = (1,k⁻¹,k⁻¹) := by
    rw [map_inv, he]
    simp
  have hh := coneRays_mul_right ε b u v he' ha
  rwa [mul_assoc, e.mul_inv, mul_one] at hh

theorem coneRays_stable (φ : O →+* R)
    (hε : ∀ x : O, ε (qModMk d x) = (Ideal.Quotient.mk W x, φ x, φ (starO x)))
    (b : (O ⧸ W)ˣ) (u v : Rˣ) (e : Oˣ) (he : e ∈ coneE W) (a : QMod d) :
    a * qModMk d e ∈ coneRays ε b u v ↔ a ∈ coneRays ε b u v := by
  let k := Units.map φ.toMonoidHom e
  let e' := coneUnitMap (qModMk d) e
  have h : ε (qModMk d e) = (1,φ e,φ e) := by
    rw [hε, (coneE_mem W e).mp he |>.2, (coneE_mem W e).mp he |>.1]
  have he' : coneCRTUnits ε e' = (1,k,k) := by
    apply Prod.ext
    · apply Units.ext
      exact congrArg Prod.fst h
    apply Prod.ext
    · apply Units.ext
      exact congrArg (fun p => p.2.1) h
    · apply Units.ext
      exact congrArg (fun p => p.2.2) h
  exact coneRays_mul ε b u v he' a

lemma coneCoordinates_surjective (φ : O →+* R) (hφ : Function.Surjective φ)
    (h₁ : IsCoprime W (RingHom.ker φ))
    (h₂ : IsCoprime W (RingHom.ker (φ.comp starO.toRingHom)))
    (h₃ : IsCoprime (RingHom.ker φ) (RingHom.ker (φ.comp starO.toRingHom))) :
    Function.Surjective (coneCoordinates W φ) := by
  rintro ⟨a,b,c⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := hφ b
  obtain ⟨z, rfl⟩ := hφ c
  let ψ := φ.comp starO.toRingHom
  let J : Fin 3 → Ideal O := ![W, RingHom.ker φ, RingHom.ker ψ]
  let v : Fin 3 → O := ![x, y, starO z]
  have hj : Pairwise (fun i j => IsCoprime (J i) (J j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact h₁ | exact h₂ | exact h₃ |
        exact h₁.symm | exact h₂.symm | exact h₃.symm
  obtain ⟨t, ht⟩ := Ideal.pi_quotient_surjective (I := J) hj
    (fun i => Ideal.Quotient.mk (J i) (v i))
  have ht₁ : t - y ∈ RingHom.ker φ := Ideal.Quotient.eq.mp (ht 1)
  have ht₂ : t - starO z ∈ RingHom.ker ψ := Ideal.Quotient.eq.mp (ht 2)
  have he₁ : φ t = φ y := sub_eq_zero.mp ((map_sub φ _ _).symm.trans ht₁)
  have he₂ : ψ t = ψ (starO z) := sub_eq_zero.mp ((map_sub ψ _ _).symm.trans ht₂)
  change φ (starO t) = φ (starO (starO z)) at he₂
  rw [starO_involutive z] at he₂
  exact ⟨t, Prod.ext (ht 0) (Prod.ext he₁ he₂)⟩

lemma coneCoordinates_modulus (hpid : IsPrincipalIdealRing O)
    [Finite (O ⧸ W)] [Finite R] (φ : O →+* R) :
    ∃ d : O, d ≠ 0 ∧ spanI d = RingHom.ker (coneCoordinates W φ) := by
  let ψ := coneCoordinates W φ
  have hne : RingHom.ker ψ ≠ ⊥ := by
    intro he
    have hfin : Finite O := Finite.of_injective ψ ((RingHom.injective_iff_ker_eq_bot ψ).mpr he)
    exact Infinite.not_finite hfin
  refine ⟨Submodule.IsPrincipal.generator (RingHom.ker ψ), ?_,
    Ideal.span_singleton_generator (RingHom.ker ψ)⟩
  intro hz
  exact hne ((Ideal.span_singleton_generator (RingHom.ker ψ)).symm.trans
    (Ideal.span_singleton_eq_bot.mpr hz))

theorem coneRays_mem_iff (b : (O ⧸ W)ˣ) (u v : Rˣ) (a : QMod d) :
    a ∈ coneRays ε b u v ↔ ∃ x : Rˣ,
      ε a = ((b : O ⧸ W), (u : R) * (x : R), (v : R) * (x : R)) := by
  have h (x : Rˣ) :
      ε (↑((coneCRTUnits ε).symm (b,u*x,v*x)) : QMod d) =
        ((b : O ⧸ W), (u : R) * (x : R), (v : R) * (x : R)) := by
    have he := (coneCRTUnits ε).apply_symm_apply (b,u*x,v*x)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (fun p => p.1.val) he
    · exact congrArg (fun p => p.2.1.val) he
    · exact congrArg (fun p => p.2.2.val) he
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,h x⟩
  · rintro ⟨x,hx⟩
    exact ⟨x, ε.injective ((h x).trans hx.symm)⟩

end CRT

/-- Over a tuple of fields, the parameter in the event is exactly y/z
on the chosen half. On the other half this same parameter is forced by
the cross-products in coneEvent. -/
theorem coneRays_event_iff {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)]
    {d : O} {W : Ideal O} (φ : ∀ i, O →+* F i)
    (ε : QMod d ≃+* (O ⧸ W) × (∀ i, F i) × (∀ i, F i))
    (hε : ∀ y : O, ε (qModMk d y) =
      (Ideal.Quotient.mk W y, (fun i => φ i y), (fun i => φ i (starO y))))
    (b z : O) {b' : (O ⧸ W)ˣ} {u v : (∀ i, F i)ˣ}
    (hb : (b' : O ⧸ W) = Ideal.Quotient.mk W b)
    (hu : (u : ∀ i, F i) = fun i => φ i z)
    (hv : (v : ∀ i, F i) = fun i => φ i (starO z)) (y : O) :
    qModMk d y ∈ coneRays ε b' u v ↔ coneEvent W b z φ y := by
  have hu' (i : ι) : φ i z ≠ 0 := by
    have h : IsUnit ((u : ∀ i, F i) i) := u.isUnit.apply i
    rw [hu] at h
    exact h.ne_zero
  have hv' (i : ι) : φ i (starO z) ≠ 0 := by
    have h : IsUnit ((v : ∀ i, F i) i) := v.isUnit.apply i
    rw [hv] at h
    exact h.ne_zero
  rw [coneRays_mem_iff, hε, hb, hu, hv]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj hx
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₁
    refine ⟨h₀, fun i => ?_⟩
    have hx' : (x : ∀ i, F i) i ≠ 0 := (x.isUnit.apply i).ne_zero
    have hy : φ i y = φ i z * (x : ∀ i, F i) i := congrFun h₂ i
    have hys : φ i (starO y) = φ i (starO z) * (x : ∀ i, F i) i := congrFun h₃ i
    rw [hy, hys]
    exact ⟨mul_ne_zero (hu' i) hx', mul_ne_zero (hv' i) hx', by ring⟩
  · rintro ⟨h₀,h⟩
    let f : ∀ i, F i := fun i => φ i y / φ i z
    have hf : IsUnit f := Pi.isUnit_iff.mpr fun i =>
      isUnit_iff_ne_zero.mpr (div_ne_zero (h i).1 (hu' i))
    refine ⟨hf.unit, Prod.ext h₀ (Prod.ext ?_ ?_)⟩
    · funext i
      change φ i y = φ i z * (φ i y / φ i z)
      exact (mul_div_cancel₀ _ (hu' i)).symm
    · funext i
      change φ i (starO y) = φ i (starO z) * (φ i y / φ i z)
      rw [← mul_div_assoc, eq_div_iff (hu' i), mul_comm (φ i (starO z))]
      exact (h i).2.2.symm


section SplitPairs

theorem starO_root : starO root20 = root20 ^ 19 := by
  let σ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
  let ι := σ.comp (algebraMap O K)
  have hi : Function.Injective ι := σ.injective.comp RingOfIntegers.coe_injective
  apply hi
  have h := primitive.map_of_injective hi
  have hs : ι (starO root20) = conj (ι root20) := starO_at_place σ root20
  rw [hs, ← Complex.inv_eq_conj (h.norm'_eq_one (by decide)), map_pow]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', h.pow_eq_one])

variable {p : ℕ}

lemma split_primitive (hp : p.Prime) (hp₂₀ : 20 < p) (φ : O →+* ZMod p) :
    IsPrimitiveRoot (φ root20) 20 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero ((20 : ℕ) : ZMod p) := ⟨fun he =>
    hp₂₀.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 20 p).mp he))⟩
  apply Polynomial.isRoot_cyclotomic_iff.mp
  rw [← Polynomial.map_cyclotomic 20 φ]
  exact (primitive.isRoot_cyclotomic (by decide)).map φ

def splitHalf (φ : O →+* ZMod p) (i : Fin 4) : O →+* ZMod p :=
  ![φ, φ.comp periodRotate, (φ.comp periodRotate).comp periodRotate,
    ((φ.comp periodRotate).comp periodRotate).comp periodRotate] i

def splitPair (φ : O →+* ZMod p) (i : Bool × Fin 4) : O →+* ZMod p :=
  if i.1 then (splitHalf φ i.2).comp starO.toRingHom else splitHalf φ i.2

def splitExponent (i : Bool × Fin 4) : ℕ :=
  if i.1 then ![19,17,11,13] i.2 else ![1,3,9,7] i.2

private lemma splitHalf_root_aux {R : Type} [CommRing R] (φ : R →+* ZMod p)
    (f : R →+* R) (r : R) (hf : f r = r ^ 3) (hr : φ r ^ 20 = 1) (i : Fin 4) :
    (![φ, φ.comp f, (φ.comp f).comp f, ((φ.comp f).comp f).comp f] i) r =
      φ r ^ (![1,3,9,7] i : ℕ) := by
  fin_cases i <;> simp [hf, map_pow, ← pow_mul]
  rw [show 27 = 20 + 7 by decide, pow_add, hr, one_mul]

private lemma splitPair_pow (a : ZMod p) (h : a ^ 20 = 1) (i : Fin 4) :
    (a ^ (![1,3,9,7] i : ℕ)) ^ 19 = a ^ (![19,17,11,13] i : ℕ) := by
  fin_cases i <;> simp [← pow_mul]
  · rw [show 57 = 20 * 2 + 17 by decide, pow_add, pow_mul, h, one_pow, one_mul]
  · rw [show 171 = 20 * 8 + 11 by decide, pow_add, pow_mul, h, one_pow, one_mul]
  · rw [show 133 = 20 * 6 + 13 by decide, pow_add, pow_mul, h, one_pow, one_mul]

theorem splitPair_root (φ : O →+* ZMod p) (i : Bool × Fin 4) :
    splitPair φ i root20 = φ root20 ^ splitExponent i := by
  have h : φ root20 ^ 20 = 1 := by rw [← map_pow, primitive.pow_eq_one, map_one]
  have hhalf (j : Fin 4) : splitHalf φ j root20 = φ root20 ^ (![1,3,9,7] j : ℕ) :=
    splitHalf_root_aux φ periodRotate root20 periodRotate_root h j
  unfold splitPair splitExponent
  split
  · rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      starO_root, map_pow, hhalf, splitPair_pow _ h]
  · exact hhalf _

lemma splitPair_kernel_injective (hp : p.Prime) (hp₂₀ : 20 < p) (φ : O →+* ZMod p) :
    Function.Injective (fun i => RingHom.ker (splitPair φ i)) := by
  let : Fact p.Prime := ⟨hp⟩
  intro i j he
  let a := (splitPair φ i root20).val
  have hi : root20 - a ∈ RingHom.ker (splitPair φ i) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  change RingHom.ker (splitPair φ i) = RingHom.ker (splitPair φ j) at he
  rw [he, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at hi
  unfold a at hi
  rw [ZMod.natCast_zmod_val, splitPair_root, splitPair_root] at hi
  have ht : ∀ k, splitExponent k < 20 := by decide
  have hinj : ∀ k l, splitExponent k = splitExponent l → k = l := by decide
  exact hinj i j ((split_primitive hp hp₂₀ φ).pow_inj (ht i) (ht j) hi.symm)

lemma splitCoord_surjective (hp : p.Prime) (φ : O →+* ZMod p) :
    Function.Surjective φ := by
  let : NeZero p := ⟨hp.ne_zero⟩
  intro x
  exact ⟨(x.val : O), (map_natCast _ _).trans (ZMod.natCast_zmod_val x)⟩

lemma splitCoord_coprime (hp : p.Prime) (φ : O →+* ZMod p)
    (W : Ideal O) (hW : ¬p ∣ W.absNorm) : IsCoprime W (RingHom.ker φ) := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : φ (W.absNorm : O) ≠ 0 := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr hW
  obtain ⟨x,hx⟩ := splitCoord_surjective hp φ (φ (W.absNorm : O))⁻¹
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  refine Submodule.mem_sup.mpr ⟨x * W.absNorm, W.mul_mem_left x W.absNorm_mem,
    1 - x * W.absNorm, ?_, by ring⟩
  rw [RingHom.mem_ker, map_sub, map_one, map_mul, hx, inv_mul_cancel₀ hne, sub_self]

end SplitPairs

section SplitTuple
variable {D : Finset ℕ}

/-- Product of the selected four places at each rational prime. -/
def splitTuple (φ : ∀ p : D, O →+* ZMod p.val) :
    O →+* (∀ i : D × Fin 4, ZMod i.1.val) :=
  RingHom.pi fun i => splitHalf (φ i.1) i.2

def pairIdeal (φ : ∀ p : D, O →+* ZMod p.val) (i : D × Bool × Fin 4) :=
  RingHom.ker (splitPair (φ i.1) i.2)

lemma pairIdeal_injective (φ : ∀ p : D, O →+* ZMod p.val)
    (hp : ∀ p : D, p.val.Prime) (hp₂₀ : ∀ p : D, 20 < p.val) :
    Function.Injective (pairIdeal φ) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ he
  have hmem : (p.val : O) ∈ pairIdeal φ (p,i) := by
    unfold pairIdeal
    rw [RingHom.mem_ker, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  rw [he] at hmem
  change splitPair (φ q) j (p.val : O) = 0 at hmem
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hmem
  have heq : q = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hp q) (hp p)).mp hmem)
  subst q
  exact Prod.ext rfl (splitPair_kernel_injective (hp p) (hp₂₀ p) (φ p) he)

/-- All eight places are independent, including after fixing the residue
modulo W. Within a conjugate pair the two entries use the same base map. -/
theorem splitTuple_surjective (φ : ∀ p : D, O →+* ZMod p.val)
    (hp : ∀ p : D, p.val.Prime) (hp₂₀ : ∀ p : D, 20 < p.val)
    (W : Ideal O) (hW : ∀ p : D, ¬p.val ∣ W.absNorm) :
    Function.Surjective (coneCoordinates W (splitTuple φ)) := by
  rintro ⟨a,b,c⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hl (i : D × Bool × Fin 4) : ∃ y : O,
      splitPair (φ i.1) i.2 y = if i.2.1 then c (i.1,i.2.2) else b (i.1,i.2.2) :=
    splitCoord_surjective (hp i.1) _ _
  choose y hy using hl
  let J : Option (D × Bool × Fin 4) → Ideal O := fun o => o.elim W (pairIdeal φ)
  let v : Option (D × Bool × Fin 4) → O := fun o => o.elim x y
  have hmax (i : D × Bool × Fin 4) : (pairIdeal φ i).IsMaximal := by
    let : Fact i.1.val.Prime := ⟨hp i.1⟩
    exact RingHom.ker_isMaximal_of_surjective (splitPair (φ i.1) i.2)
      (splitCoord_surjective (hp i.1) _)
  have hj : Pairwise (fun i j => IsCoprime (J i) (J j)) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact splitCoord_coprime (hp j.1) (splitPair (φ j.1) j.2) W (hW j.1)
    | some i =>
      cases j with
      | none => exact (splitCoord_coprime (hp i.1) (splitPair (φ i.1) i.2) W (hW i.1)).symm
      | some j =>
        let : (pairIdeal φ i).IsMaximal := hmax i
        let : (pairIdeal φ j).IsMaximal := hmax j
        exact Ideal.isCoprime_of_isMaximal (I := pairIdeal φ i) (J := pairIdeal φ j)
          (fun he => hij (congrArg some (pairIdeal_injective φ hp hp₂₀ he)))
  obtain ⟨t,ht⟩ := Ideal.pi_quotient_surjective (I := J) hj
    (fun i => Ideal.Quotient.mk (J i) (v i))
  have he (i : D × Bool × Fin 4) :
      splitPair (φ i.1) i.2 t = if i.2.1 then c (i.1,i.2.2) else b (i.1,i.2.2) := by
    have hz : t - y i ∈ pairIdeal φ i := Ideal.Quotient.eq.mp (ht (some i))
    rw [pairIdeal, RingHom.mem_ker, map_sub, sub_eq_zero] at hz
    exact hz.trans (hy i)
  refine ⟨t,Prod.ext (ht none) (Prod.ext ?_ ?_)⟩
  · funext i
    exact he (i.1,false,i.2)
  · funext i
    exact he (i.1,true,i.2)

end SplitTuple

section SplitData

abbrev HalfRing (D : Finset ℕ) := ∀ i : D × Fin 4, ZMod i.1.val

theorem split_base_map {p : ℕ} (hp : p.Prime) (hp₂₀ : 20 < p) (hr : p ≡ 1 [MOD 20]) :
    Nonempty (O →+* ZMod p) := by
  let : IsCyclotomicExtension {20} ℚ K := CyclotomicField.isCyclotomicExtension 20 ℚ
  obtain ⟨P, -, hP⟩ := exists_split_prime_twenty (F := K) hp hr hp₂₀
  let : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (hP ▸ hp.ne_zero)
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  have hcard : Fintype.card (O ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card]
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using hP
  exact ⟨(ZMod.ringEquivOfPrime _ hp hcard).symm.toRingHom.comp (Ideal.Quotient.mk P)⟩

theorem splitTuple_unit {D : Finset ℕ} (φ : ∀ p : D, O →+* ZMod p.val)
    (hp : ∀ p : D, p.val.Prime) {z : O} (hz : ∀ p : D, ¬p.val ∣ nrm z) :
    IsUnit (splitTuple φ z) ∧ IsUnit (splitTuple φ (starO z)) := by
  have h (p : D) (ψ : O →+* ZMod p.val) : IsUnit (ψ z) := by
    let : Fact p.val.Prime := ⟨hp p⟩
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    have hle : Ideal.span {z} ≤ RingHom.ker ψ :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzero)
    have hm := hle (Ideal.absNorm_mem (Ideal.span {z}))
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff,
      Ideal.absNorm_span_singleton] at hm
    exact hz p hm
  exact ⟨Pi.isUnit_iff.mpr fun i => h i.1 (splitHalf (φ i.1) i.2),
    Pi.isUnit_iff.mpr fun i => h i.1 ((splitHalf (φ i.1) i.2).comp starO.toRingHom)⟩

/-- Choose the actual common principal modulus, without excluding any
extra rational primes beyond the fixed level and the ramified primes. -/
theorem exists_coneCRT (hpid : IsPrincipalIdealRing O)
    (W : Ideal O) (hW : W ≠ ⊥) (D : Finset ℕ)
    (hp : ∀ p ∈ D, Nat.Prime p ∧ 20 < p ∧ p ≡ 1 [MOD 20] ∧ ¬p ∣ W.absNorm) :
    ∃ (d : O) (φ : ∀ p : D, O →+* ZMod p.val)
      (ε : QMod d ≃+* (O ⧸ W) × HalfRing D × HalfRing D),
      d ≠ 0 ∧ ∀ x : O, ε (qModMk d x) =
        (Ideal.Quotient.mk W x, splitTuple φ x, splitTuple φ (starO x)) := by
  let : Finite (O ⧸ W) := (Ideal.absNorm_ne_zero_iff W).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr hW)
  let : ∀ p : D, NeZero p.val := fun p => ⟨(hp _ p.property).1.ne_zero⟩
  let φ (p : D) := Classical.choice (split_base_map (hp _ p.property).1
    (hp _ p.property).2.1 (hp _ p.property).2.2.1)
  obtain ⟨d,hd,hker⟩ := coneCoordinates_modulus (W := W) hpid (splitTuple φ)
  have hs := splitTuple_surjective φ (fun p => (hp _ p.property).1)
    (fun p => (hp _ p.property).2.1) W (fun p => (hp _ p.property).2.2.2)
  exact ⟨d,φ,coneCRT _ hker hs,hd,coneCRT_apply _ hker hs⟩

theorem halfRing_card (D : Finset ℕ) (hp : ∀ p ∈ D, Nat.Prime p) :
    Nat.card (HalfRing D) = (∏ p ∈ D, p) ^ 4 := by
  let : ∀ p : D, NeZero p.val := fun p => ⟨(hp _ p.property).ne_zero⟩
  rw [Nat.card_eq_fintype_card]
  unfold HalfRing
  rw [Fintype.card_pi, Fintype.prod_prod_type]
  simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_pow]
  exact congrArg (fun z : ℕ => z ^ 4) (Finset.prod_attach D (fun p => p))

theorem halfRing_units_card (D : Finset ℕ) (hp : ∀ p ∈ D, Nat.Prime p) :
    Nat.card (HalfRing D)ˣ = (∏ p ∈ D, (p - 1)) ^ 4 := by
  let : ∀ p : D, NeZero p.val := fun p => ⟨(hp _ p.property).ne_zero⟩
  unfold HalfRing
  rw [Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi,
    Fintype.prod_prod_type]
  have ht (p : D) : p.val.totient = p.val - 1 := Nat.totient_prime (hp _ p.property)
  simp only [ZMod.card_units_eq_totient, ht, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Finset.prod_pow]
  exact congrArg (fun z : ℕ => z ^ 4) (Finset.prod_attach D (fun p => p - 1))

theorem coneCRT_norm {D : Finset ℕ} (hp : ∀ p ∈ D, Nat.Prime p)
    {d : O} {W : Ideal O} (ε : QMod d ≃+* (O ⧸ W) × HalfRing D × HalfRing D) :
    nrm d = W.absNorm * (∏ p ∈ D, p) ^ 8 := by
  rw [← natCard_qMod, Nat.card_congr ε.toEquiv, Nat.card_prod, Nat.card_prod,
    halfRing_card D hp, ← pow_add]
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

end SplitData

end
end Twenty
end
