import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.FrameTypes
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.RamificationInertia.Basic
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part009OrderTheory
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part064PrimeIdeals

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Zeros
section

/-!
# Sum of orders at zeros

Use the fundamental identity for Dedekind domains (ramification and
inertia). Via inversion this gives finiteness for principal divisors
and degree of poles.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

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
  obtain ⟨a, rfl⟩ := constants_surj m y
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

private theorem zeros [IsCurve F] {x : F} (hx : Nonconstant x) :
    ∃ s : Finset (Place F), (∀ P, P ∈ s ↔ 0 < P.ord x) ∧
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
  let f : t ↪ Place F :=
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
    rw [inertia_one p m.asIdeal, mul_one, ← Ideal.ramificationIdx'_eq_ramificationIdx p m.asIdeal hp,
      ← hxA]
    exact ord_eq_e m X (fun e => hx.ne_zero (by rw [← hxA, e]; rfl))

private theorem support : FinitenessOfSupport where
  toPlaceTheory := placeTheory
  finite {F} _ _ _ x := by
    by_cases hx : Nonconstant x
    · obtain ⟨s, hs, -⟩ := zeros hx
      obtain ⟨t, ht, -⟩ := zeros hx.inv
      refine (s.finite_toSet.union t.finite_toSet).subset (fun P (h : P.ord x ≠ 0) => ?_)
      change P ∈ s ∨ P ∈ t
      rw [hs, ht, P.ord_inv]
      omega
    obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    simp

local instance fieldoctpack66p0 : OAI.linearFormFieldType (@support) := @support

open IntermediateField

theorem divisorTheory : DivisorTheory where
  toFinitenessOfSupport := support
  fdeg_eq {F} _ _ _ x hx := by
    -- Adjoin equality as in FunctionField/Degree.
    have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
      adjoin_simple_le_iff.mpr (K⟮z⟯.inv_mem (mem_adjoin_simple_self K z))
    have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    obtain ⟨s, hs, h⟩ := zeros hx.inv
    have heq : (poles x).support = s := by
      ext P
      rw [hs, Finsupp.mem_support_iff, Ne, poles_apply_eq_zero, Place.Reg, P.ord_inv]
      omega
    rw [← Int.ofNat_inj, ← deg_poles, deg_apply, heq, ← he, ← h]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [hs, P.ord_inv, neg_pos] at hP
    rw [poles_apply_of_neg hP, P.ord_inv]
  separate := separate

end FunctionField

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch
section

/-!
# Weak Riemann-Roch

The deficiency is bounded on a sequence of divisors with dimensions
going to infinity (use a field basis and powers of a parameter).
Thus it is bounded everywhere by monotonicity also under adding
divisors with a section. This gives the genus; then every sufficiently
high degree divisor attains this maximum deficiency.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace FunctionField

open IntermediateField Module

variable {F : Type} [Field F] [Algebra K F]

private theorem lin_pow {x : F} (hx : Nonconstant x) :
    LinearIndependent K (fun n : ℕ => x ^ n) := by
  have := (Polynomial.basisMonomials K).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx.transcendental))
  simpa [Function.comp_def, Polynomial.coe_basisMonomials] using this

variable [DivisorTheory] [IsCurve F]

private theorem sequence {x : F} (hx : Nonconstant x) :
    ∃ D : Divisor F, ∀ n : ℕ, n * fdeg x ≤ ell (n • poles x + D) := by
  have := hx.finite
  let d := finrank K⟮x⟯ F
  let b : Basis (Fin d) K⟮x⟯ F := finBasis K⟮x⟯ F
  let D := ∑ j, poles (b j)
  refine ⟨D, fun n => ?_⟩
  let y : K⟮x⟯ := ⟨x, mem_adjoin_simple_self K x⟩
  have hy : Nonconstant y := (nonconstant_map_iff K⟮x⟯.val).mp hx
  let v (i : Fin n) := y ^ (i : ℕ)
  have hv : LinearIndependent K v := (lin_pow hy).comp _ Fin.val_injective
  let S := space (n • poles x + D)
  have mem (i : Fin n) (j : Fin d) : v i • b j ∈ S := by
    unfold S
    rw [Algebra.smul_def]
    unfold v
    rw [map_pow]
    apply mul_mem_space
    · change x ^ (i : ℕ) ∈ space (n • poles x)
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

private def defect (D : Divisor F) : ℤ := deg D + 1 - ell D

private theorem mono : Monotone (defect (F := F)) := by
  intro D E h
  have := deficiency_mono h
  unfold defect
  omega

private theorem defect_le {D E : Divisor F} (h : 0 < ell (E - D)) :
    defect D ≤ defect E := by
  obtain ⟨x, -, hx⟩ := ell_pos_iff_effective.mp h
  rw [← add_sub_assoc, sub_nonneg] at hx
  simpa [defect, ell_divs_add] using mono hx

variable (F)

private theorem bounded : ∃ c : ℤ, ∀ D : Divisor F, defect D ≤ c := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  obtain ⟨G, hG⟩ := sequence hx
  refine ⟨deg G + 1, fun D => (mono (show D ≤ D ⊔ 0 from le_sup_left)).trans ?_⟩
  let H := D ⊔ 0
  obtain ⟨n, hn⟩ := exists_nat_gt (deg H)
  let E := n • poles x + G
  have hE : (n : ℤ) * fdeg x ≤ (ell E : ℤ) := by exact_mod_cast hG n
  have hEH : 0 < ell (E - H) := by
    have := deficiency_mono (sub_le_self E (show 0 ≤ H from le_sup_right))
    rw [map_sub] at this
    have : (n : ℤ) ≤ n * (fdeg x : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ hx.fdeg_pos
    omega
  refine (defect_le hEH).trans ?_
  have : deg E = (n : ℤ) * fdeg x + deg G := by
    rw [show E = _ + _ from rfl, map_add, map_nsmul, deg_poles, nsmul_eq_mul]
  unfold defect
  omega

private theorem attained : (∃ D : Divisor F, defect D = genus F) ∧
    (∀ D : Divisor F, defect D ≤ genus F) := by
  obtain ⟨c, hc⟩ := bounded F
  obtain ⟨_, ⟨D, rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : Divisor F, defect E = z)
    ⟨c, by rintro _ ⟨E, rfl⟩; exact hc E⟩ ⟨_, 0, rfl⟩
  have max (E : Divisor F) := hm _ ⟨E, rfl⟩
  have h (E : Divisor F) := Int.toNat_le_toNat (max E)
  have hg : genus F = (defect D).toNat := by
    change (⨆ E : Divisor F, (defect E).toNat) = _
    exact le_antisymm (ciSup_le h)
      (le_ciSup ⟨_, by rintro _ ⟨E, rfl⟩; exact h E⟩ D)
  have h0 : 0 ≤ defect D := by simpa [defect] using max 0
  rw [hg, Int.toNat_of_nonneg h0]
  exact ⟨⟨D, rfl⟩, max⟩

private theorem high :
    ∃ n : ℤ, ∀ E : Divisor F, n ≤ deg E →
      (ell E : ℤ) = deg E + 1 - genus F := by
  obtain ⟨⟨D, hD⟩, max⟩ := attained F
  refine ⟨genus F + deg D, fun E hE => ?_⟩
  have h : 0 < ell (E - D) := by
    have := max (E - D)
    rw [defect, map_sub] at this
    omega
  have he := le_antisymm (max E) (hD.ge.trans (defect_le h))
  unfold defect at he
  omega

theorem weakRR : RiemannRochBounds where
  toDivisorTheory := inferInstance
  rr_lower {L} _ _ _ D := by
    have := (attained L).2 D
    unfold defect at this
    omega
  rr_high L _ _ _ := high L

end FunctionField

end OAI.NumberTheory.Vojta.Unbounded.Four

end
end
