import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Teichmuller
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-
Adapted from https://github.com/CBirkbeck/AINTLIB/blob/160e446617a2168c34c95bbe7a76c4105b392434/projects/FltRegularBernoulli/BernoulliRegular/Characters.lean
Apache License 2.0.
-/

section

noncomputable section

open PadicInt IsLocalRing

namespace BernoulliRegular

variable (p : ℕ) [hp : Fact p.Prime]





noncomputable def maximalIdealQuotientEquivZMod : ℤ_[p] ⧸ maximalIdeal ℤ_[p] ≃+* ZMod p :=
  PadicInt.residueField

instance maximalIdealQuotient_charP : CharP (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) p :=
  charP_of_injective_ringHom (f := (maximalIdealQuotientEquivZMod p).symm.toRingHom)
    (maximalIdealQuotientEquivZMod p).symm.injective p

instance maximalIdealQuotient_finite : Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) :=
  Finite.of_equiv _ (maximalIdealQuotientEquivZMod p).symm.toEquiv





noncomputable def teichmuller : ZMod p →*₀ ℤ_[p] :=
  (Perfection.teichmuller₀ p (maximalIdeal ℤ_[p])).comp <|
    (PerfectionMap.id p (ℤ_[p] ⧸ maximalIdeal ℤ_[p])).equiv.toRingHom.toMonoidWithZeroHom.comp
      (maximalIdealQuotientEquivZMod p).symm.toRingHom.toMonoidWithZeroHom

variable {p}

@[simp]
lemma teichmuller_zero : teichmuller p 0 = 0 := map_zero _

@[simp]
lemma teichmuller_one : teichmuller p 1 = 1 := map_one _

@[simp]
lemma teichmuller_mul (a b : ZMod p) : teichmuller p (a * b) = teichmuller p a * teichmuller p b :=
  map_mul _ _ _


@[simp]
lemma toZMod_teichmuller (a : ZMod p) : PadicInt.toZMod (teichmuller p a) = a := by
  change PadicInt.toZMod
    (Perfection.teichmuller₀ p (maximalIdeal ℤ_[p])
      ((PerfectionMap.id p (ℤ_[p] ⧸ maximalIdeal ℤ_[p])).equiv
        ((maximalIdealQuotientEquivZMod p).symm a))) = a
  rw [PadicInt.toZMod_eq_residueField_comp_residue, RingHom.comp_apply]
  change PadicInt.residueField (Ideal.Quotient.mk _ _) = a
  rw [Perfection.mk_teichmuller₀, PerfectionMap.comp_equiv]



  exact (maximalIdealQuotientEquivZMod p).apply_symm_apply a


lemma teichmuller_pow_sub_one {a : ZMod p} (ha : a ≠ 0) : teichmuller p a ^ (p - 1) = 1 := by
  rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one]


lemma isUnit_teichmuller {a : ZMod p} (ha : a ≠ 0) : IsUnit (teichmuller p a) :=
  IsUnit.of_pow_eq_one (teichmuller_pow_sub_one ha) (by have := hp.1.one_lt; omega)


@[simp]
lemma teichmuller_eq_zero_iff {a : ZMod p} : teichmuller p a = 0 ↔ a = 0 :=
  ⟨fun h ↦ not_imp_not.mp (fun ha ↦ (isUnit_teichmuller ha).ne_zero) h,
    fun h ↦ h ▸ teichmuller_zero⟩


lemma teichmuller_injective : Function.Injective (teichmuller p) := fun _ _ hab ↦ by
  simpa using congrArg PadicInt.toZMod hab



lemma teichmuller_pow_card (a : ZMod p) : teichmuller p a ^ p = teichmuller p a := by
  rw [← map_pow, ZMod.pow_card]



lemma teichmuller_sModEq_pow_val (a : ZMod p) :
    teichmuller p a ≡ (a.val : ℤ_[p]) ^ p [SMOD (maximalIdeal ℤ_[p]) ^ 2] := by

  have h_base : teichmuller p a ≡ (a.val : ℤ_[p]) [SMOD maximalIdeal ℤ_[p]] := by
    rw [SModEq.sub_mem, ← ker_toZMod, RingHom.mem_ker, map_sub, toZMod_teichmuller,
      map_natCast, ZMod.natCast_val, ZMod.cast_id, sub_self]

  have hp_mem : ((p : ℕ) : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [maximalIdeal_eq_span_p]; exact Ideal.subset_span rfl
  have h_pow := h_base.pow_pow_add_one hp_mem 1

  rwa [pow_one, teichmuller_pow_card] at h_pow



lemma teichmuller_sub_pow_val_mem_pow_two (a : ZMod p) :
    teichmuller p a - (a.val : ℤ_[p]) ^ p ∈ (maximalIdeal ℤ_[p]) ^ 2 :=
  SModEq.sub_mem.mp (teichmuller_sModEq_pow_val a)





noncomputable def teichmullerChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℤ_[p] p where
  toFun := teichmuller p
  map_one' := map_one _
  map_mul' := map_mul _
  map_nonunit' := fun a ha ↦ by
    rw [show a = 0 from by_contra fun hne ↦ ha (isUnit_iff_ne_zero.mpr hne), teichmuller_zero]

@[simp]
lemma teichmullerChar_apply (a : ZMod p) : teichmullerChar p a = teichmuller p a := rfl





lemma teichmuller_isPrimitiveRoot_of_generator {g : (ZMod p)ˣ}
    (hg_gen : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    IsPrimitiveRoot (teichmuller p (g : ZMod p)) (p - 1) := by
  refine ⟨?_, fun l hl ↦ ?_⟩
  ·
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one,
      Units.val_one, map_one]
  ·

    have h_units : g ^ l = 1 := Units.ext <| by
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact teichmuller_injective (by rwa [map_pow, map_one])
    have h_order : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg_gen, Nat.card_eq_fintype_card, ZMod.card_units]
    rw [← h_order]; exact orderOf_dvd_of_pow_eq_one h_units

instance : NeZero (p - 1) := ⟨by have := hp.1.two_le; omega⟩


instance : HasEnoughRootsOfUnity ℤ_[p] (p - 1) where
  prim := by
    obtain ⟨g, hg_gen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    exact ⟨teichmuller p (g : ZMod p), teichmuller_isPrimitiveRoot_of_generator hg_gen⟩
  cyc := inferInstance



lemma exponent_zmod_units : Monoid.exponent (ZMod p)ˣ = p - 1 := by
  rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units]

variable (p) in


lemma dirichletCharacter_mulEquiv_zmodUnits :
    Nonempty (DirichletCharacter ℤ_[p] p ≃* (ZMod p)ˣ) := by
  haveI : NeZero p := ⟨hp.1.ne_zero⟩
  haveI : HasEnoughRootsOfUnity ℤ_[p] (Monoid.exponent (ZMod p)ˣ) :=
    exponent_zmod_units (p := p) ▸ inferInstance
  exact DirichletCharacter.mulEquiv_units ℤ_[p] p



lemma card_dirichletCharacter : Nat.card (DirichletCharacter ℤ_[p] p) = p - 1 := by
  haveI : NeZero p := ⟨hp.1.ne_zero⟩
  haveI : HasEnoughRootsOfUnity ℤ_[p] (Monoid.exponent (ZMod p)ˣ) :=
    exponent_zmod_units (p := p) ▸ inferInstance
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    Nat.totient_prime hp.1]



lemma teichmullerChar_pow_sub_one_eq_one : (teichmullerChar p) ^ (p - 1) = 1 := by
  apply MulChar.ext
  intro a
  rw [MulChar.pow_apply_coe, teichmullerChar_apply, MulChar.one_apply_coe]
  exact teichmuller_pow_sub_one a.ne_zero



lemma orderOf_teichmullerChar : orderOf (teichmullerChar p) = p - 1 := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one teichmullerChar_pow_sub_one_eq_one) ?_



  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have h_apply := congrArg (fun χ : DirichletCharacter ℤ_[p] p ↦ χ (g : ZMod p))
    (pow_orderOf_eq_one (teichmullerChar p))
  simp only [MulChar.pow_apply_coe, teichmullerChar_apply, MulChar.one_apply_coe] at h_apply
  exact (teichmuller_isPrimitiveRoot_of_generator hg_gen).2 _ h_apply



lemma teichmullerChar_pow_eq_one_iff (n : ℕ) : (teichmullerChar p) ^ n = 1 ↔ (p - 1) ∣ n := by
  refine ⟨fun hpow ↦ ?_, ?_⟩
  · simpa [orderOf_teichmullerChar (p := p)] using orderOf_dvd_of_pow_eq_one hpow
  · rintro ⟨m, rfl⟩
    rw [← orderOf_teichmullerChar (p := p), pow_mul, pow_orderOf_eq_one, one_pow]

lemma teichmullerChar_pow_ne_one_of_not_dvd {n : ℕ} (hn : ¬ (p - 1) ∣ n) :
    (teichmullerChar p) ^ n ≠ 1 :=
  mt (teichmullerChar_pow_eq_one_iff (p := p) n).mp hn



instance : IsCyclic (DirichletCharacter ℤ_[p] p) :=
  isCyclic_of_orderOf_eq_card (teichmullerChar p) <| by
    rw [orderOf_teichmullerChar, ← card_dirichletCharacter (p := p)]





lemma dirichletCharacter_sum_eq_zero_of_ne_one
    {χ : DirichletCharacter ℤ_[p] p} (hχ : χ ≠ 1) :
    ∑ a : ZMod p, χ a = 0 :=
  MulChar.sum_eq_zero_of_ne_one hχ





def IsOddUnitCharacter (χ : MulChar (ZMod p)ˣ ℚ) : Prop :=
  χ (-1 : (ZMod p)ˣ) = -1

lemma IsOddUnitCharacter.ne_one {χ : MulChar (ZMod p)ˣ ℚ}
    (hχ_odd : IsOddUnitCharacter (p := p) χ) :
    χ ≠ 1 := by
  intro hχ
  have hval : χ (-1 : (ZMod p)ˣ) = 1 := by
    rw [hχ]
    exact MulChar.one_apply (R' := ℚ) (Group.isUnit (-1 : (ZMod p)ˣ))
  rw [hχ_odd] at hval
  norm_num at hval



lemma teichmuller_neg_one (hp_odd : p ≠ 2) : teichmuller p (-1) = -1 := by
  have h_sq : teichmuller p (-1 : ZMod p) ^ 2 = 1 := by
    rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]
  rcases sq_eq_one_iff.mp h_sq with h1 | h_neg
  · haveI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.1.two_le (Ne.symm hp_odd)⟩
    exact absurd (by simpa using congrArg PadicInt.toZMod h1) ZMod.neg_one_ne_one
  · exact h_neg


lemma teichmullerChar_odd (hp_odd : p ≠ 2) : (teichmullerChar p).Odd :=
  show teichmullerChar p (-1) = -1 by rw [teichmullerChar_apply]; exact teichmuller_neg_one hp_odd


lemma padicInt_neg_one_ne_one : (-1 : ℤ_[p]) ≠ 1 := fun h ↦ by
  have : (2 : ℤ) = 0 := by exact_mod_cast (by linear_combination -h : (2 : ℤ_[p]) = 0)
  norm_num at this


lemma teichmullerChar_pow_apply_neg_one (hp_odd : p ≠ 2) (i : ℕ) :
    ((teichmullerChar p) ^ i) (-1 : ZMod p) = (-1 : ℤ_[p]) ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero, pow_zero]; exact MulChar.one_apply isUnit_one.neg
  · rw [MulChar.pow_apply' _ hi.ne', teichmullerChar_apply, teichmuller_neg_one hp_odd]



lemma teichmullerChar_pow_even_iff (hp_odd : p ≠ 2) (i : ℕ) :
    ((teichmullerChar p) ^ i).Even ↔ Even i := by
  change ((teichmullerChar p) ^ i) (-1) = 1 ↔ Even i
  rw [teichmullerChar_pow_apply_neg_one hp_odd, neg_one_pow_eq_one_iff_even padicInt_neg_one_ne_one]


lemma teichmullerChar_pow_odd_iff (hp_odd : p ≠ 2) (i : ℕ) :
    ((teichmullerChar p) ^ i).Odd ↔ Odd i := by
  change ((teichmullerChar p) ^ i) (-1) = -1 ↔ Odd i
  rw [teichmullerChar_pow_apply_neg_one hp_odd,
    neg_one_pow_eq_neg_one_iff_odd padicInt_neg_one_ne_one]

end BernoulliRegular
