import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book078LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book082GlobalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book085LocalClassFieldTheory

-- ValuedFieldTheory.LocalField.DiscreteValuationField.PadicPowerIndex
section
noncomputable section

universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory

namespace LocalFieldTheory.DiscreteValuationField

variable {p : ℕ} [Fact p.Prime]

def normalizedLocalNatAbs (p d n : ℕ) : ℚ :=
  (p : ℚ) ^ (-(d * padicValNat p n : ℕ) : ℤ)

omit [Fact p.Prime] in

theorem one_div_normalizedLocalNatAbs (d n : ℕ) :
    1 / normalizedLocalNatAbs p d n =
      (p ^ (d * padicValNat p n) : ℕ) := by
  simp [normalizedLocalNatAbs, div_eq_mul_inv]
  norm_cast

theorem nsmulAddSubgroup_padicInt_eq_span (n : ℕ) :
    LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n =
      (Ideal.span ({(n : ℤ_[p])} : Set ℤ_[p])).toAddSubgroup := by
  ext x
  rw [LocalFieldTheory.mem_nsmulAddSubgroup_iff]
  change (∃ y : ℤ_[p], n • y = x) ↔
    x ∈ Ideal.span ({(n : ℤ_[p])} : Set ℤ_[p])
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    simp [nsmul_eq_mul]
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    simp [nsmul_eq_mul]

theorem padicInt_valuation_natCast (n : ℕ) :
    (n : ℤ_[p]).valuation = padicValNat p n := by
  have h : (((n : ℤ_[p]) : ℚ_[p])).valuation =
      (padicValNat p n : ℤ) := by
    simpa only [Nat.padicValNat_def, PadicInt.coe_natCast] using
      Padic.valuation_natCast (p := p) n
  rw [PadicInt.valuation_coe] at h
  exact_mod_cast h

theorem padicInt_span_natCast_eq_span_p_pow_padicValNat
    (n : ℕ) (hn : n ≠ 0) :
    Ideal.span ({(n : ℤ_[p])} : Set ℤ_[p]) =
      Ideal.span ({(p : ℤ_[p]) ^ padicValNat p n} : Set ℤ_[p]) := by
  rw [Ideal.span_singleton_eq_span_singleton]
  have hnZ : (n : ℤ_[p]) ≠ 0 := by exact_mod_cast hn
  have hfactor := PadicInt.unitCoeff_spec hnZ
  rw [padicInt_valuation_natCast] at hfactor
  rw [hfactor]
  exact associated_unit_mul_left _ _ (PadicInt.unitCoeff hnZ).isUnit

theorem nsmulAddSubgroup_padicInt_eq_ker_toZModPow
    (n : ℕ) (hn : n ≠ 0) :
    LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n =
      (PadicInt.toZModPow (p := p) (padicValNat p n)).toAddMonoidHom.ker := by
  rw [nsmulAddSubgroup_padicInt_eq_span,
    padicInt_span_natCast_eq_span_p_pow_padicValNat n hn,
    ← PadicInt.ker_toZModPow]
  rfl

noncomputable def padicIntNsmulQuotientEquivZMod
    (n : ℕ) (hn : n ≠ 0) :
    ℤ_[p] ⧸ LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n ≃+
      ZMod (p ^ padicValNat p n) := by
  let f : ℤ_[p] →+ ZMod (p ^ padicValNat p n) :=
    (PadicInt.toZModPow (p := p) (padicValNat p n)).toAddMonoidHom
  have hf : Function.Surjective f :=
    ZMod.ringHom_surjective
      (PadicInt.toZModPow (p := p) (padicValNat p n))
  have hker : LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n = f.ker := by
    simpa [f] using nsmulAddSubgroup_padicInt_eq_ker_toZModPow
      (p := p) n hn
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)

noncomputable instance finite_padicInt_nsmulQuotient
    (n : ℕ) [NeZero n] :
    Finite (ℤ_[p] ⧸ LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n) :=
  Finite.of_equiv (ZMod (p ^ padicValNat p n))
    (padicIntNsmulQuotientEquivZMod (p := p) n (NeZero.ne n)).symm.toEquiv

theorem card_padicInt_nsmulQuotient
    (n : ℕ) [NeZero n] :
    Nat.card (ℤ_[p] ⧸ LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n) =
      p ^ padicValNat p n := by
  rw [Nat.card_congr (padicIntNsmulQuotientEquivZMod
    (p := p) n (NeZero.ne n)).toEquiv, Nat.card_zmod]

noncomputable def padicIntPiNsmulQuotientEquiv
    {ι : Type u} (n : ℕ) (hn : n ≠ 0) :
    (ι → ℤ_[p]) ⧸ LocalFieldTheory.nsmulAddSubgroup (ι → ℤ_[p]) n ≃+
      (ι → ZMod (p ^ padicValNat p n)) := by
  let a := padicValNat p n
  let f : (ι → ℤ_[p]) →+ (ι → ZMod (p ^ a)) :=
    { toFun := fun x i => PadicInt.toZModPow a (x i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  have hf : Function.Surjective f := by
    intro y
    have hcoord : ∀ i : ι, ∃ x : ℤ_[p],
        PadicInt.toZModPow a x = y i := by
      intro i
      exact ZMod.ringHom_surjective (PadicInt.toZModPow a) (y i)
    choose x hx using hcoord
    refine ⟨x, ?_⟩
    ext i
    exact hx i
  have hkerOne : LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n =
      (PadicInt.toZModPow (p := p) a).toAddMonoidHom.ker := by
    simpa [a] using nsmulAddSubgroup_padicInt_eq_ker_toZModPow
      (p := p) n hn
  have hker : LocalFieldTheory.nsmulAddSubgroup (ι → ℤ_[p]) n = f.ker := by
    ext x
    constructor
    · intro hx
      rw [LocalFieldTheory.mem_nsmulAddSubgroup_iff] at hx
      rcases hx with ⟨y, rfl⟩
      change f (n • y) = 0
      ext i
      have hi : n • y i ∈ LocalFieldTheory.nsmulAddSubgroup ℤ_[p] n :=
        (LocalFieldTheory.mem_nsmulAddSubgroup_iff (A := ℤ_[p])).2 ⟨y i, rfl⟩
      rw [hkerOne] at hi
      exact hi
    · intro hx
      change f x = 0 at hx
      have hcoord : ∀ i : ι, ∃ y : ℤ_[p], n • y = x i := by
        intro i
        rw [← LocalFieldTheory.mem_nsmulAddSubgroup_iff]
        rw [hkerOne]
        change PadicInt.toZModPow a (x i) = 0
        exact congrFun hx i
      choose y hy using hcoord
      rw [LocalFieldTheory.mem_nsmulAddSubgroup_iff]
      refine ⟨y, ?_⟩
      funext i
      exact hy i
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)

noncomputable instance finite_padicInt_finPi_nsmulQuotient
    (d n : ℕ) [NeZero n] :
    Finite ((Fin d → ℤ_[p]) ⧸
      LocalFieldTheory.nsmulAddSubgroup (Fin d → ℤ_[p]) n) :=
  Finite.of_equiv
    (Fin d → ZMod (p ^ padicValNat p n))
    (padicIntPiNsmulQuotientEquiv
      (p := p) (ι := Fin d) n (NeZero.ne n)).symm.toEquiv

theorem card_padicInt_finPi_nsmulQuotient
    (d n : ℕ) [NeZero n] :
    Nat.card ((Fin d → ℤ_[p]) ⧸
        LocalFieldTheory.nsmulAddSubgroup (Fin d → ℤ_[p]) n) =
      p ^ (d * padicValNat p n) := by
  rw [Nat.card_congr
    (padicIntPiNsmulQuotientEquiv
      (p := p) (ι := Fin d) n (NeZero.ne n)).toEquiv,
    Nat.card_pi]
  simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← pow_mul, Nat.mul_comm]

noncomputable instance finite_padicInt_pi_nsmulQuotient_of_coprime
    {ι : Type u} (n : ℕ) [NeZero n] [Fact (Nat.Coprime n p)] :
    Finite ((ι → ℤ_[p]) ⧸ LocalFieldTheory.nsmulAddSubgroup (ι → ℤ_[p]) n) := by
  have hpnd : ¬ p ∣ n :=
    (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp
      (Fact.out : Nat.Coprime n p).symm
  have hv : padicValNat p n = 0 :=
    by simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd hpnd
  let target := ι → ZMod (p ^ padicValNat p n)
  let toUnit : target → PUnit := fun _ => PUnit.unit
  have hsub : Subsingleton target := by
    dsimp only [target]
    rw [hv, pow_zero]
    infer_instance
  let : Finite target :=
    Finite.of_injective toUnit fun x y _ => hsub.elim x y
  exact Finite.of_equiv target
    (padicIntPiNsmulQuotientEquiv
      (p := p) (ι := ι) n (NeZero.ne n)).symm.toEquiv

theorem card_padicInt_pi_nsmulQuotient_of_coprime
    {ι : Type u} (n : ℕ) [NeZero n] [Fact (Nat.Coprime n p)] :
    Nat.card ((ι → ℤ_[p]) ⧸
        LocalFieldTheory.nsmulAddSubgroup (ι → ℤ_[p]) n) = 1 := by
  rw [Nat.card_congr
    (padicIntPiNsmulQuotientEquiv (p := p) (ι := ι) n (NeZero.ne n)).toEquiv]
  have hpnd : ¬ p ∣ n :=
    (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp
      (Fact.out : Nat.Coprime n p).symm
  have hv : padicValNat p n = 0 :=
    by simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd hpnd
  rw [hv, pow_zero]
  exact Nat.card_unique

theorem nsmulAddKernel_padicInt_pi_eq_bot
    {ι : Type u} (n : ℕ) (hn : n ≠ 0) :
    LocalFieldTheory.nsmulAddKernel (ι → ℤ_[p]) n = ⊥ := by
  have hnZ : (n : ℤ_[p]) ≠ 0 := by exact_mod_cast hn
  ext x
  rw [LocalFieldTheory.mem_nsmulAddKernel_iff]
  simp only [AddSubgroup.mem_bot]
  constructor
  · intro hx
    funext i
    have hi := congrFun hx i
    change n • x i = 0 at hi
    rw [nsmul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hnZ
  · rintro rfl
    simp

noncomputable instance finite_nsmulAddKernel_padicInt_pi
    {ι : Type u} (n : ℕ) [NeZero n] :
    Finite (LocalFieldTheory.nsmulAddKernel (ι → ℤ_[p]) n) := by
  rw [nsmulAddKernel_padicInt_pi_eq_bot (p := p) n (NeZero.ne n)]
  infer_instance

theorem card_nsmulAddKernel_padicInt_pi
    {ι : Type u} (n : ℕ) [NeZero n] :
    Nat.card (LocalFieldTheory.nsmulAddKernel (ι → ℤ_[p]) n) = 1 := by
  rw [nsmulAddKernel_padicInt_pi_eq_bot (p := p) n (NeZero.ne n)]
  exact Nat.card_unique

section Product

variable (A B : Type*) [AddCommGroup A] [AddCommGroup B]

theorem card_nsmulAddQuotient_product (n : ℕ)
    [Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n)]
    [Finite (B ⧸ LocalFieldTheory.nsmulAddSubgroup B n)] :
    Nat.card ((A × B) ⧸ LocalFieldTheory.nsmulAddSubgroup (A × B) n) =
      Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) *
        Nat.card (B ⧸ LocalFieldTheory.nsmulAddSubgroup B n) := by
  calc
    Nat.card ((A × B) ⧸ LocalFieldTheory.nsmulAddSubgroup (A × B) n) =
        Nat.card (Multiplicative (A × B) ⧸
          (powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).range) :=
      (LocalFieldTheory.card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient
        (A × B) n).symm
    _ = Nat.card (Multiplicative A ⧸
          (powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).range) *
        Nat.card (Multiplicative B ⧸
          (powMonoidHom n : (Multiplicative B) →* (Multiplicative B)).range) :=
      LocalFieldTheory.card_nthPowerQuotient_eq_mul_of_mulEquiv_prod
        (Multiplicative (A × B)) (Multiplicative A) (Multiplicative B) n
        (MulEquiv.prodMultiplicative A B)
    _ = Nat.card (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) *
        Nat.card (B ⧸ LocalFieldTheory.nsmulAddSubgroup B n) := by
      rw [LocalFieldTheory.card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient,
        LocalFieldTheory.card_multiplicative_nthPowerQuotient_eq_additive_nsmulQuotient]

theorem card_nsmulAddKernel_product (n : ℕ)
    [Finite (LocalFieldTheory.nsmulAddKernel A n)]
    [Finite (LocalFieldTheory.nsmulAddKernel B n)] :
    Nat.card (LocalFieldTheory.nsmulAddKernel (A × B) n) =
      Nat.card (LocalFieldTheory.nsmulAddKernel A n) * Nat.card (LocalFieldTheory.nsmulAddKernel B n) := by
  calc
    Nat.card (LocalFieldTheory.nsmulAddKernel (A × B) n) =
        Nat.card ((powMonoidHom n : (Multiplicative (A × B)) →* (Multiplicative (A × B))).ker) :=
      (LocalFieldTheory.card_multiplicative_nthPowerKernel_eq_nsmulAddKernel
        (A × B) n).symm
    _ = Nat.card ((powMonoidHom n : (Multiplicative A × Multiplicative B) →* (Multiplicative A × Multiplicative B)).ker) := by
      rw [Nat.card_congr
        (LocalFieldTheory.nthPowerKernelEquivOfMulEquiv
          (Multiplicative (A × B))
          (Multiplicative A × Multiplicative B) n
          (MulEquiv.prodMultiplicative A B)).toEquiv]
    _ = Nat.card ((powMonoidHom n : (Multiplicative A) →* (Multiplicative A)).ker) *
        Nat.card ((powMonoidHom n : (Multiplicative B) →* (Multiplicative B)).ker) :=
      LocalFieldTheory.card_nthPowerKernelProduct (Multiplicative A) (Multiplicative B) n
    _ = Nat.card (LocalFieldTheory.nsmulAddKernel A n) * Nat.card (LocalFieldTheory.nsmulAddKernel B n) := by
      rw [LocalFieldTheory.card_multiplicative_nthPowerKernel_eq_nsmulAddKernel,
        LocalFieldTheory.card_multiplicative_nthPowerKernel_eq_nsmulAddKernel]

end Product

theorem card_finite_prod_padicInt_finPi_nsmulQuotient_eq_kernel_mul
    (T : Type*) [AddCommGroup T] [Finite T]
    (d n : ℕ) [NeZero n] :
    Nat.card ((T × (Fin d → ℤ_[p])) ⧸
        LocalFieldTheory.nsmulAddSubgroup (T × (Fin d → ℤ_[p])) n) =
      Nat.card (LocalFieldTheory.nsmulAddKernel (T × (Fin d → ℤ_[p])) n) *
        p ^ (d * padicValNat p n) := by
  rw [card_nsmulAddQuotient_product,
    LocalFieldTheory.card_additive_nsmulQuotient_eq_nsmulKernel,
    card_padicInt_finPi_nsmulQuotient (p := p) d n,
    card_nsmulAddKernel_product,
    card_nsmulAddKernel_padicInt_pi (p := p) n]
  simp

theorem card_finite_prod_padicInt_pi_nsmulQuotient_eq_kernel_of_coprime
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    (n : ℕ) [NeZero n] [Fact (Nat.Coprime n p)] :
    Nat.card ((T × (ι → ℤ_[p])) ⧸
        LocalFieldTheory.nsmulAddSubgroup (T × (ι → ℤ_[p])) n) =
      Nat.card (LocalFieldTheory.nsmulAddKernel (T × (ι → ℤ_[p])) n) := by
  rw [card_nsmulAddQuotient_product,
    LocalFieldTheory.card_additive_nsmulQuotient_eq_nsmulKernel,
    card_padicInt_pi_nsmulQuotient_of_coprime (p := p) n,
    card_nsmulAddKernel_product,
    card_nsmulAddKernel_padicInt_pi (p := p) n]

section LocalFieldIndex

variable {K : Type u} [Field K]

theorem card_fieldUnits_nthPowerQuotient_of_mixedPrincipalUnitStructure
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (T : Type*) [AddCommGroup T] [Finite T]
    (d : ℕ) {n : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (Fin d → ℤ_[p]))) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * (Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
        p ^ (d * padicValNat p n)) := by
  exact card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_logEquiv
    (F := F) hπ (A := T × (Fin d → ℤ_[p])) e
      (card_finite_prod_padicInt_finPi_nsmulQuotient_eq_kernel_mul
        (p := p) T d n)

theorem card_fieldUnits_nthPowerQuotient_of_mixedPrincipalUnitStructure_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (T : Type*) [AddCommGroup T] [Finite T]
    (d : ℕ) {n : ℕ} [NeZero n]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (Fin d → ℤ_[p]))) :
    (Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) : ℚ) =
      (n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) : ℕ) /
        normalizedLocalNatAbs p d n := by
  rw [card_fieldUnits_nthPowerQuotient_of_mixedPrincipalUnitStructure
    (p := p) (F := F) hπ T d e]
  push_cast
  have hdefect :
      (p : ℚ) ^ (d * padicValNat p n) =
        1 / normalizedLocalNatAbs p d n := by
    calc
      (p : ℚ) ^ (d * padicValNat p n) =
          ((p ^ (d * padicValNat p n) : ℕ) : ℚ) := by norm_cast
      _ = 1 / normalizedLocalNatAbs p d n :=
        (one_div_normalizedLocalNatAbs (p := p) d n).symm
  rw [hdefect]
  ring

theorem card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    (T : Type*) [AddCommGroup T] [Finite T]
    (d : ℕ) {n : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (Fin d → ℤ_[p]))) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) *
        p ^ (d * padicValNat p n) := by
  exact card_unit_nthPowerQuotient_eq_mul_unitKernel_of_logEquiv
    (F := F) (A := T × (Fin d → ℤ_[p])) e
      (card_finite_prod_padicInt_finPi_nsmulQuotient_eq_kernel_mul
        (p := p) T d n)

theorem card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure_fieldKernel
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (T : Type*) [AddCommGroup T] [Finite T]
    (d : ℕ) {n : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (Fin d → ℤ_[p]))) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) *
        p ^ (d * padicValNat p n) := by
  rw [card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure
    (p := p) (F := F) T d e]
  rw [card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F := F) hπ n]

theorem card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    (T : Type*) [AddCommGroup T] [Finite T]
    (d : ℕ) {n : ℕ} [NeZero n]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (Fin d → ℤ_[p]))) :
    (Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) : ℚ) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) /
        normalizedLocalNatAbs p d n := by
  rw [card_units_nthPowerQuotient_of_mixedPrincipalUnitStructure_fieldKernel
    (p := p) (F := F) hπ T d e]
  push_cast
  have hdefect :
      (p : ℚ) ^ (d * padicValNat p n) =
        1 / normalizedLocalNatAbs p d n := by
    calc
      (p : ℚ) ^ (d * padicValNat p n) =
          ((p ^ (d * padicValNat p n) : ℕ) : ℚ) := by norm_cast
      _ = 1 / normalizedLocalNatAbs p d n :=
        (one_div_normalizedLocalNatAbs (p := p) d n).symm
  rw [hdefect]
  ring

theorem card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitStructure
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (ι → ℤ_[p]))) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  simpa only [Nat.mul_one] using
    card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_logEquiv
      (F := F) hπ (A := T × (ι → ℤ_[p])) (c := 1) e
        (by
          rw [Nat.mul_one]
          exact
            card_finite_prod_padicInt_pi_nsmulQuotient_eq_kernel_of_coprime
              (p := p) (ι := ι) T n)

theorem card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitStructure_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (ι → ℤ_[p]))) :
    (Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) : ℚ) =
      (n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) : ℕ) /
        normalizedLocalNatAbs p 0 n := by
  rw [card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitStructure
    (p := p) (F := F) hπ T e]
  simp [normalizedLocalNatAbs]

theorem card_units_nthPowerQuotient_of_equalPrincipalUnitStructure
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (ι → ℤ_[p]))) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) := by
  simpa only [Nat.mul_one] using
    card_unit_nthPowerQuotient_eq_mul_unitKernel_of_logEquiv
      (F := F) (A := T × (ι → ℤ_[p])) (c := 1) e
        (by
          rw [Nat.mul_one]
          exact
            card_finite_prod_padicInt_pi_nsmulQuotient_eq_kernel_of_coprime
              (p := p) (ι := ι) T n)

theorem card_units_nthPowerQuotient_of_equalPrincipalUnitStructure_fieldKernel
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (ι → ℤ_[p]))) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  rw [card_units_nthPowerQuotient_of_equalPrincipalUnitStructure
    (p := p) (F := F) T e]
  rw [card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F := F) hπ n]

theorem card_units_nthPowerQuotient_of_equalPrincipalUnitStructure_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} (T : Type*) [AddCommGroup T] [Finite T]
    {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (T × (ι → ℤ_[p]))) :
    (Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) : ℚ) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) /
        normalizedLocalNatAbs p 0 n := by
  rw [card_units_nthPowerQuotient_of_equalPrincipalUnitStructure_fieldKernel
    (p := p) (F := F) hπ T e]
  simp [normalizedLocalNatAbs]

theorem card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitProduct
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (ι → ℤ_[p])) :
    Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  simpa only [Nat.mul_one] using
    card_fieldUnits_nthPowerQuotient_eq_mul_fieldKernel_of_logEquiv
      (F := F) hπ (A := ι → ℤ_[p]) (c := 1) e
        (by
          rw [card_padicInt_pi_nsmulQuotient_of_coprime
              (p := p) n,
            card_nsmulAddKernel_padicInt_pi (p := p) n])

theorem card_units_nthPowerQuotient_of_equalPrincipalUnitProduct
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (ι → ℤ_[p])) :
    Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) := by
  have hunit :
      Nat.card (F.valuationSubringˣ ⧸
          (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) =
        Nat.card
          ((powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).ker) := by
    simpa only [Nat.mul_one] using
      card_unit_nthPowerQuotient_eq_mul_unitKernel_of_logEquiv
        (F := F) (A := ι → ℤ_[p]) (c := 1) e
          (by
            rw [card_padicInt_pi_nsmulQuotient_of_coprime
                (p := p) n,
              card_nsmulAddKernel_padicInt_pi (p := p) n])
  rw [hunit]
  exact (card_fieldUnits_nthPowerKernel_eq_unit_nthPowerKernel
    (F := F) hπ n).symm

theorem card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitProduct_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (ι → ℤ_[p])) :
    (Nat.card (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) : ℚ) =
      (n * Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) : ℕ) /
        normalizedLocalNatAbs p 0 n := by
  rw [card_fieldUnits_nthPowerQuotient_of_equalPrincipalUnitProduct
    (p := p) (F := F) hπ e]
  simp [normalizedLocalNatAbs]

theorem card_units_nthPowerQuotient_of_equalPrincipalUnitProduct_rationalFormula
    (F : CompleteDVF.{u, 0} K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {ι : Type u} {n : ℕ} [NeZero n] [Fact (Nat.Coprime n p)]
    [Finite
      ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ⧸
        (powMonoidHom n : ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) →* ((LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)).range)]
    (e : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 ≃*
      Multiplicative (ι → ℤ_[p])) :
    (Nat.card (F.valuationSubringˣ ⧸
        (powMonoidHom n : F.valuationSubringˣ →* F.valuationSubringˣ).range) : ℚ) =
      Nat.card ((powMonoidHom n : Kˣ →* Kˣ).ker) /
        normalizedLocalNatAbs p 0 n := by
  rw [card_units_nthPowerQuotient_of_equalPrincipalUnitProduct
    (p := p) (F := F) hπ e]
  simp [normalizedLocalNatAbs]

end LocalFieldIndex

end LocalFieldTheory.DiscreteValuationField
end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedPrimitiveUniformizer
section
noncomputable section

open scoped Polynomial Topology

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

private noncomputable local instance
    padicCompletedPrimitiveUniformizerTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

private noncomputable local instance
    padicCompletedPrimitiveUniformizerTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

private noncomputable local instance
    padicCompletedPrimitiveUniformizerTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

private theorem completedPolynomial_eval₂_mem_ideal_of_coeff_mem
    {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (I : Ideal S) (P : Polynomial R) (z : S)
    (hcoeff : ∀ i, f (P.coeff i) ∈ I) :
    P.eval₂ f z ∈ I := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact Ideal.sum_mem _ fun i _ =>
    Ideal.mul_mem_right (z ^ i) I (hcoeff i)

private theorem
    padicCompletedPrimitiveRootInteger_addVal_and_ramificationIndex
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (padicCompletedLevelCompleteDVF p n).valuationSubring
        (padicCompletedPrimitiveRootInteger p n) = 1 ∧
      ramificationIndex
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF =
        degree
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF := by
  let A := padicCompletedUnramifiedField p
  let E := padicCompletedLevelField p n
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let Q := padicCompletedPrimitivePolynomialInteger p n
  let d := (p - 1) * p ^ n
  let e := ramificationIndex base.toDVF target.toDVF
  let f := residueDegree base.toDVF target.toDVF
  let 𝔭 := base.maximalIdeal
  let 𝔓 := target.maximalIdeal
  let j := integerMap base.toDVF target.toDVF
  let root := padicCompletedPrimitiveRootInteger p n
  let R := Q - Polynomial.X ^ d
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let πA : base.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p π
  let : IsScalarTower base.valuationSubring
      target.valuationSubring E :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
      (Nat.pow_pos (Fact.out : p.Prime).pos)
  have hdne : d ≠ 0 := Nat.ne_of_gt hdpos
  have hQnatDegree : Q.natDegree = d := by
    simpa only [Q, d] using
      padicCompletedPrimitivePolynomialInteger_natDegree p n
  have hQmonic : Q.Monic := by
    simpa only [Q] using
      padicCompletedPrimitivePolynomialInteger_monic p n
  have hQeisenstein : Q.IsEisensteinAt 𝔭 := by
    simpa only [Q, 𝔭, base] using
      padicCompletedPrimitivePolynomialInteger_isEisensteinAt p n
  have hdegree : degree base.toDVF target.toDVF = d := by
    change Module.finrank A E = d
    calc
      Module.finrank A E =
          (padicCompletedPrimitivePowerBasis p n).dim :=
        PowerBasis.finrank (padicCompletedPrimitivePowerBasis p n)
      _ =
          (minpoly A
            (padicCompletedPrimitivePowerBasis p n).gen).natDegree :=
        (padicCompletedPrimitivePowerBasis p n).natDegree_minpoly.symm
      _ =
          (padicCompletedPrimitivePolynomial p n).natDegree := by
        rw [padicCompletedPrimitivePowerBasis_gen,
          padicCompletedPrimitiveRoot_minpoly]
      _ = d := by
        simpa only [d] using
          padicCompletedPrimitivePolynomial_natDegree p n
  have hfund : d = e * f := by
    calc
      d = degree base.toDVF target.toDVF := hdegree.symm
      _ = e * f := by
        simpa only [e, f] using
          degree_eq_ramificationIndex_mul_residueDegree_of_finite_separable
            base target
  have he_ne : e ≠ 0 := by
    intro he
    apply hdne
    rw [hfund, he, zero_mul]
  have hf_ne : f ≠ 0 := by
    intro hf
    apply hdne
    rw [hfund, hf, mul_zero]
  have hele : e ≤ d := by
    rw [hfund]
    exact Nat.le_mul_of_pos_right e (Nat.pos_of_ne_zero hf_ne)
  have hRcoeff (i : ℕ) : R.coeff i ∈ 𝔭 := by
    rcases lt_trichotomy i d with hi | hi | hi
    · have hQi : Q.coeff i ∈ 𝔭 := by
        apply hQeisenstein.mem
        rwa [hQnatDegree]
      change (Q - Polynomial.X ^ d).coeff i ∈ 𝔭
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (ne_of_lt hi), sub_zero]
      exact hQi
    · subst i
      have hQd : Q.coeff d = 1 := by
        rw [← hQnatDegree]
        exact hQmonic.coeff_natDegree
      change (Q - Polynomial.X ^ d).coeff d ∈ 𝔭
      rw [Polynomial.coeff_sub, hQd, Polynomial.coeff_X_pow,
        ite_eq_left rfl, sub_self]
      exact 𝔭.zero_mem
    · have hQi : Q.coeff i = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rwa [hQnatDegree]
      change (Q - Polynomial.X ^ d).coeff i ∈ 𝔭
      rw [Polynomial.coeff_sub, hQi, Polynomial.coeff_X_pow,
        ite_eq_right (ne_of_gt hi), sub_zero]
      exact 𝔭.zero_mem
  have hR_eval_mem_map :
      R.eval₂ j root ∈ Ideal.map j 𝔭 :=
    completedPolynomial_eval₂_mem_ideal_of_coeff_mem
      j (Ideal.map j 𝔭) R root
      (fun i => Ideal.mem_map_of_mem j (hRcoeff i))
  have hmap :
      Ideal.map j 𝔭 = 𝔓 ^ e := by
    simpa only [j, 𝔭, 𝔓, e] using
      maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex
        base target
  have hR_eval_mem_pow : R.eval₂ j root ∈ 𝔓 ^ e := by
    rw [← hmap]
    exact hR_eval_mem_map
  have hroot : Q.eval₂ j root = 0 := by
    simpa only [Polynomial.aeval_def, Q, j, root, base, target,
      integerMap] using
      padicCompletedPrimitiveRootInteger_aeval p n
  have hQdecomp : Q = Polynomial.X ^ d + R := by
    calc
      Q = (Q - Polynomial.X ^ d) + Polynomial.X ^ d :=
        (sub_add_cancel Q (Polynomial.X ^ d)).symm
      _ = Polynomial.X ^ d + R := by rw [add_comm]
  have hrootDecomp : root ^ d + R.eval₂ j root = 0 := by
    rw [hQdecomp, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X] at hroot
    exact hroot
  have hrootMem : root ∈ 𝔓 := by
    simpa only [root, 𝔓, target] using
      padicCompletedPrimitiveRootInteger_mem_maximalIdeal p n
  have hdivCoeff (i : ℕ) : R.divX.coeff i ∈ 𝔭 := by
    rw [Polynomial.coeff_divX]
    exact hRcoeff (i + 1)
  let tail := R.divX.eval₂ j root
  have htail_mem_map : tail ∈ Ideal.map j 𝔭 :=
    completedPolynomial_eval₂_mem_ideal_of_coeff_mem
      j (Ideal.map j 𝔭) R.divX root
      (fun i => Ideal.mem_map_of_mem j (hdivCoeff i))
  have htail_mem_pow : tail ∈ 𝔓 ^ e := by
    rw [← hmap]
    exact htail_mem_map
  have hrootTailMem : root * tail ∈ 𝔓 ^ (e + 1) := by
    rw [pow_succ]
    have hmul : tail * root ∈ 𝔓 ^ e * 𝔓 :=
      Ideal.mul_mem_mul htail_mem_pow hrootMem
    rwa [mul_comm tail root] at hmul
  have hRcoeffZero : R.coeff 0 = πA := by
    change
      (padicCompletedPrimitivePolynomialInteger p n -
        Polynomial.X ^ d).coeff 0 = πA
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right hdne.symm, sub_zero,
      padicCompletedPrimitivePolynomialInteger, Polynomial.coeff_map]
    exact congrArg (padicCompletedUnramifiedIntegerMap p)
      (standardLubinTatePrimitivePolynomial_coeff_zero (padicLocalField p) π n)
  have hπA :
      base.valuation.IsUniformizer
        (πA : padicCompletedUnramifiedField p) := by
    simpa only [base, π, πA] using
      padicCompletedUnramifiedIntegerMap_isUniformizer p
  have hπAIrreducible : Irreducible πA := by
    exact
      (IsDiscreteValuationRing.irreducible_iff_uniformizer πA).2
        (base.maximalIdeal_eq_span_uniformizer hπA)
  have hconst :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (j (R.coeff 0)) = (e : ℕ∞) := by
    rw [hRcoeffZero,
      addVal_integerMap_eq_ramificationIndex_nsmul base target πA,
      IsDiscreteValuationRing.addVal_uniformizer hπAIrreducible]
    simp only [e, nsmul_eq_mul, mul_one]
  have hR_eval :
      R.eval₂ j root = j (R.coeff 0) + root * tail := by
    have h :=
      congrArg (Polynomial.eval₂ j root)
        (Polynomial.X_mul_divX_add R)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C] at h
    calc
      R.eval₂ j root = root * tail + j (R.coeff 0) := by
        simpa only [tail] using h.symm
      _ = j (R.coeff 0) + root * tail := add_comm _ _
  have htailVal :
      ((e + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal target.valuationSubring
          (root * tail) :=
    (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
      (root * tail) (e + 1)).1 hrootTailMem
  have heCastLt :
      (e : ℕ∞) <
        IsDiscreteValuationRing.addVal target.valuationSubring
          (root * tail) := by
    exact
      (show (e : ℕ∞) < ((e + 1 : ℕ) : ℕ∞) by
        exact_mod_cast Nat.lt_succ_self e).trans_le htailVal
  have hdistinct :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (j (R.coeff 0)) ≠
        IsDiscreteValuationRing.addVal target.valuationSubring
          (root * tail) := by
    rw [hconst]
    exact ne_of_lt heCastLt
  have hRval :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (R.eval₂ j root) = (e : ℕ∞) := by
    rw [hR_eval,
      (IsDiscreteValuationRing.addVal
        target.valuationSubring).map_add_of_distinct_val hdistinct,
      hconst, min_eq_left]
    exact heCastLt.le
  have hpowEq : root ^ d = -(R.eval₂ j root) :=
    eq_neg_of_add_eq_zero_left hrootDecomp
  have hmul :
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring root =
        (e : ℕ∞) := by
    calc
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring root =
          d • IsDiscreteValuationRing.addVal
            target.valuationSubring root := by rw [nsmul_eq_mul]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (root ^ d) := by
        symm
        exact IsDiscreteValuationRing.addVal_pow root d
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (-(R.eval₂ j root)) := by rw [hpowEq]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (R.eval₂ j root) :=
        (IsDiscreteValuationRing.addVal target.valuationSubring).map_neg _
      _ = (e : ℕ∞) := hRval
  have honele :
      1 ≤ IsDiscreteValuationRing.addVal
        target.valuationSubring root := by
    simpa using
      (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
        root 1).1
        (by simpa only [pow_one] using hrootMem)
  have hdcoe : (d : ℕ∞) ≠ 0 := by
    exact_mod_cast hdne
  have hmul_le :
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring root ≤
        (d : ℕ∞) * 1 := by
    rw [hmul]
    have hcast : (e : ℕ∞) ≤ (d : ℕ∞) := by
      exact_mod_cast hele
    simpa using hcast
  have hvle :
      IsDiscreteValuationRing.addVal target.valuationSubring root ≤ 1 :=
    (ENat.mul_le_mul_left_iff hdcoe (ENat.natCast_ne_top d)).1 hmul_le
  have hrootVal :
      IsDiscreteValuationRing.addVal target.valuationSubring root = 1 :=
    le_antisymm hvle honele
  have hed : e = d := by
    rw [hrootVal, mul_one] at hmul
    exact_mod_cast hmul.symm
  have heramDegree :
      ramificationIndex
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF =
        degree
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF := by
    simpa only [base, target, e] using hed.trans hdegree.symm
  exact ⟨hrootVal, heramDegree⟩

theorem padicCompletedPrimitiveRootInteger_addVal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (padicCompletedLevelCompleteDVF p n).valuationSubring
        (padicCompletedPrimitiveRootInteger p n) = 1 :=
  (padicCompletedPrimitiveRootInteger_addVal_and_ramificationIndex
    p n).1

theorem padicCompletedLevel_ramificationIndex_eq_degree
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ramificationIndex
        (padicCompletedUnramifiedCompleteDVF p).toDVF
        (padicCompletedLevelCompleteDVF p n).toDVF =
      degree
        (padicCompletedUnramifiedCompleteDVF p).toDVF
        (padicCompletedLevelCompleteDVF p n).toDVF :=
  (padicCompletedPrimitiveRootInteger_addVal_and_ramificationIndex
    p n).2

theorem padicCompletedPrimitiveRootInteger_irreducible
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (padicCompletedPrimitiveRootInteger p n) := by
  let target := padicCompletedLevelCompleteDVF p n
  let root := padicCompletedPrimitiveRootInteger p n
  obtain ⟨ϖ, hϖ⟩ :=
    IsDiscreteValuationRing.exists_irreducible target.valuationSubring
  have hval :
      IsDiscreteValuationRing.addVal target.valuationSubring root =
        IsDiscreteValuationRing.addVal target.valuationSubring ϖ := by
    rw [padicCompletedPrimitiveRootInteger_addVal,
      IsDiscreteValuationRing.addVal_uniformizer hϖ]
  exact
    ((IsDiscreteValuationRing.addVal_eq_iff_associated root ϖ).1
      hval).symm.irreducible hϖ

theorem padicCompletedPrimitiveRoot_isUniformizer
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedLevelCompleteDVF p n).valuation.IsUniformizer
      (padicCompletedPrimitiveRootInteger p n :
        padicCompletedLevelField p n) := by
  exact Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (padicCompletedLevelCompleteDVF p n).valuation)
    (padicCompletedPrimitiveRootInteger_irreducible p n).maximalIdeal_eq

private theorem
    padicChangedUniformizerThetaValue_addVal_and_ramificationIndex
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (padicCompletedLevelCompleteDVF p n).valuationSubring
        (padicChangedUniformizerThetaValue p u n) = 1 ∧
      ramificationIndex
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF =
        (p - 1) * p ^ n := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let Q := padicChangedCompletedPrimitivePolynomialInteger p u n
  let d := (p - 1) * p ^ n
  let e := ramificationIndex base.toDVF target.toDVF
  let 𝔭 := base.maximalIdeal
  let 𝔓 := target.maximalIdeal
  let j := integerMap base.toDVF target.toDVF
  let θ := padicChangedUniformizerThetaValue p u n
  let R := Q - Polynomial.X ^ d
  let π := padicIntEquivValuationSubring p (p : ℤ_[p])
  let πu :=
    standardLubinTateChangedUniformizer
      (padicLocalField p) π u
  let πuA : base.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p πu
  let : IsScalarTower base.valuationSubring
      target.valuationSubring (padicCompletedLevelField p n) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
      (Nat.pow_pos (Fact.out : p.Prime).pos)
  have hdne : d ≠ 0 := Nat.ne_of_gt hdpos
  have hQnatDegree : Q.natDegree = d := by
    simpa only [Q, d] using
      padicChangedCompletedPrimitivePolynomialInteger_natDegree p u n
  have hQmonic : Q.Monic := by
    simpa only [Q] using
      padicChangedCompletedPrimitivePolynomialInteger_monic p u n
  have hQeisenstein : Q.IsEisensteinAt 𝔭 := by
    simpa only [Q, 𝔭, base] using
      padicChangedCompletedPrimitivePolynomialInteger_isEisensteinAt
        p u n
  have hdegree :
      degree base.toDVF target.toDVF = d := by
    let pb := padicCompletedPrimitivePowerBasis p n
    change Module.finrank
      (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) = d
    calc
      Module.finrank
          (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) =
          pb.dim :=
        PowerBasis.finrank pb
      _ =
          (minpoly (padicCompletedUnramifiedField p) pb.gen).natDegree :=
        pb.natDegree_minpoly.symm
      _ =
          (padicCompletedPrimitivePolynomial p n).natDegree := by
        rw [padicCompletedPrimitivePowerBasis_gen,
          padicCompletedPrimitiveRoot_minpoly]
      _ = d := by
        simpa only [d] using
          padicCompletedPrimitivePolynomial_natDegree p n
  have hed : e = d := by
    calc
      e =
          degree
            (padicCompletedUnramifiedCompleteDVF p).toDVF
            (padicCompletedLevelCompleteDVF p n).toDVF := by
        simpa only [e, base, target] using
          padicCompletedLevel_ramificationIndex_eq_degree p n
      _ = d := by simpa only [base, target] using hdegree
  have hRcoeff (i : ℕ) : R.coeff i ∈ 𝔭 := by
    rcases lt_trichotomy i d with hi | hi | hi
    · have hQi : Q.coeff i ∈ 𝔭 := by
        apply hQeisenstein.mem
        rwa [hQnatDegree]
      change (Q - Polynomial.X ^ d).coeff i ∈ 𝔭
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (ne_of_lt hi), sub_zero]
      exact hQi
    · subst i
      have hQd : Q.coeff d = 1 := by
        rw [← hQnatDegree]
        exact hQmonic.coeff_natDegree
      change (Q - Polynomial.X ^ d).coeff d ∈ 𝔭
      rw [Polynomial.coeff_sub, hQd, Polynomial.coeff_X_pow,
        ite_eq_left rfl, sub_self]
      exact 𝔭.zero_mem
    · have hQi : Q.coeff i = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rwa [hQnatDegree]
      change (Q - Polynomial.X ^ d).coeff i ∈ 𝔭
      rw [Polynomial.coeff_sub, hQi, Polynomial.coeff_X_pow,
        ite_eq_right (ne_of_gt hi), sub_zero]
      exact 𝔭.zero_mem
  have hmap :
      Ideal.map j 𝔭 = 𝔓 ^ e := by
    simpa only [j, 𝔭, 𝔓, e] using
      maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex
        base target
  have hθmem : θ ∈ 𝔓 := by
    have hadic : IsAdic 𝔓 := rfl
    have h𝔓nhds :
        ((𝔓 : Ideal target.valuationSubring) :
          Set target.valuationSubring) ∈
            𝓝 (0 : target.valuationSubring) := by
      simpa only [pow_one] using
        (hadic.hasBasis_nhds_zero.mem_of_mem (i := 1) trivial)
    have hThetaEval :=
      padicChangedUniformizerThetaValue_hasEval p u n
    obtain ⟨m, hm⟩ :=
      hThetaEval.exists_pow_mem_of_mem_nhds h𝔓nhds
    exact
      (IsLocalRing.maximalIdeal.isMaximal
        target.valuationSubring).isPrime.mem_of_pow_mem m hm
  have hcomp :
      j.comp (padicCompletedUnramifiedIntegerMap p) =
        padicCompletedLevelPadicIntegerCoefficientHom p n := by
    ext z
    rw [RingHom.comp_apply, integerMap_apply,
      padicCompletedUnramifiedIntegerMap_coe,
      padicCompletedLevelPadicIntegerCoefficientHom_coe]
    rfl
  have hroot : Q.eval₂ j θ = 0 := by
    have h :=
      padicChangedUniformizerThetaValue_isRoot p u n
    rw [Polynomial.IsRoot, Polynomial.eval_map] at h
    change
      Polynomial.eval₂ j θ
          ((standardLubinTatePrimitivePolynomial
            (padicLocalField p) πu n).map
              (padicCompletedUnramifiedIntegerMap p)) =
        0
    rw [Polynomial.eval₂_map, hcomp]
    simpa only [πu] using h
  have hQdecomp : Q = Polynomial.X ^ d + R := by
    calc
      Q = (Q - Polynomial.X ^ d) + Polynomial.X ^ d :=
        (sub_add_cancel Q (Polynomial.X ^ d)).symm
      _ = Polynomial.X ^ d + R := by rw [add_comm]
  have hrootDecomp : θ ^ d + R.eval₂ j θ = 0 := by
    rw [hQdecomp, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X] at hroot
    exact hroot
  have hdivCoeff (i : ℕ) : R.divX.coeff i ∈ 𝔭 := by
    rw [Polynomial.coeff_divX]
    exact hRcoeff (i + 1)
  let tail := R.divX.eval₂ j θ
  have htail_mem_map : tail ∈ Ideal.map j 𝔭 :=
    completedPolynomial_eval₂_mem_ideal_of_coeff_mem
      j (Ideal.map j 𝔭) R.divX θ
      (fun i => Ideal.mem_map_of_mem j (hdivCoeff i))
  have htail_mem_pow : tail ∈ 𝔓 ^ e := by
    rw [← hmap]
    exact htail_mem_map
  have hθtail_mem : θ * tail ∈ 𝔓 ^ (e + 1) := by
    rw [pow_succ]
    have hmul : tail * θ ∈ 𝔓 ^ e * 𝔓 :=
      Ideal.mul_mem_mul htail_mem_pow hθmem
    rwa [mul_comm tail θ] at hmul
  have hRcoeffZero : R.coeff 0 = πuA := by
    change
      (padicChangedCompletedPrimitivePolynomialInteger p u n -
        Polynomial.X ^ d).coeff 0 = πuA
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right hdne.symm, sub_zero,
      padicChangedCompletedPrimitivePolynomialInteger, Polynomial.coeff_map]
    exact congrArg (padicCompletedUnramifiedIntegerMap p)
      (standardLubinTatePrimitivePolynomial_coeff_zero
        (padicLocalField p) πu n)
  have hπuA :
      base.valuation.IsUniformizer
        (πuA : padicCompletedUnramifiedField p) := by
    simpa only [base, π, πu, πuA] using
      padicChangedCompletedUniformizer_isUniformizer p u
  have hπuAIrreducible : Irreducible πuA := by
    exact
      (IsDiscreteValuationRing.irreducible_iff_uniformizer πuA).2
        (base.maximalIdeal_eq_span_uniformizer hπuA)
  have hconst :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (j (R.coeff 0)) = (e : ℕ∞) := by
    rw [hRcoeffZero,
      addVal_integerMap_eq_ramificationIndex_nsmul base target πuA,
      IsDiscreteValuationRing.addVal_uniformizer hπuAIrreducible]
    simp only [e, nsmul_eq_mul, mul_one]
  have hR_eval :
      R.eval₂ j θ = j (R.coeff 0) + θ * tail := by
    have h :=
      congrArg (Polynomial.eval₂ j θ)
        (Polynomial.X_mul_divX_add R)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C] at h
    calc
      R.eval₂ j θ = θ * tail + j (R.coeff 0) := by
        simpa only [tail] using h.symm
      _ = j (R.coeff 0) + θ * tail := add_comm _ _
  have htailVal :
      ((e + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal target.valuationSubring
          (θ * tail) :=
    (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
      (θ * tail) (e + 1)).1 hθtail_mem
  have heCastLt :
      (e : ℕ∞) <
        IsDiscreteValuationRing.addVal target.valuationSubring
          (θ * tail) := by
    exact
      (show (e : ℕ∞) < ((e + 1 : ℕ) : ℕ∞) by
        exact_mod_cast Nat.lt_succ_self e).trans_le htailVal
  have hdistinct :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (j (R.coeff 0)) ≠
        IsDiscreteValuationRing.addVal target.valuationSubring
          (θ * tail) := by
    rw [hconst]
    exact ne_of_lt heCastLt
  have hRval :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (R.eval₂ j θ) = (e : ℕ∞) := by
    rw [hR_eval,
      (IsDiscreteValuationRing.addVal
        target.valuationSubring).map_add_of_distinct_val hdistinct,
      hconst, min_eq_left]
    exact heCastLt.le
  have hpowEq : θ ^ d = -(R.eval₂ j θ) :=
    eq_neg_of_add_eq_zero_left hrootDecomp
  have hmul :
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring θ =
        (e : ℕ∞) := by
    calc
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring θ =
          d • IsDiscreteValuationRing.addVal
            target.valuationSubring θ := by rw [nsmul_eq_mul]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (θ ^ d) := by
        symm
        exact IsDiscreteValuationRing.addVal_pow θ d
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (-(R.eval₂ j θ)) := by rw [hpowEq]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (R.eval₂ j θ) :=
        (IsDiscreteValuationRing.addVal target.valuationSubring).map_neg _
      _ = (e : ℕ∞) := hRval
  have honele :
      1 ≤ IsDiscreteValuationRing.addVal
        target.valuationSubring θ := by
    simpa using
      (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
        θ 1).1
        (by simpa only [pow_one] using hθmem)
  have hdcoe : (d : ℕ∞) ≠ 0 := by
    exact_mod_cast hdne
  have hmul_le :
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring θ ≤
        (d : ℕ∞) * 1 := by
    rw [hmul, hed, mul_one]
  have hvle :
      IsDiscreteValuationRing.addVal target.valuationSubring θ ≤ 1 :=
    (ENat.mul_le_mul_left_iff hdcoe (ENat.natCast_ne_top d)).1 hmul_le
  have hθval :
      IsDiscreteValuationRing.addVal target.valuationSubring θ = 1 :=
    le_antisymm hvle honele
  exact ⟨hθval, hed⟩

theorem padicChangedUniformizerThetaValue_addVal
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (padicCompletedLevelCompleteDVF p n).valuationSubring
        (padicChangedUniformizerThetaValue p u n) = 1 :=
  (padicChangedUniformizerThetaValue_addVal_and_ramificationIndex
    p u n).1

theorem padicChangedUniformizerThetaValue_isUniformizer
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicCompletedLevelCompleteDVF p n).valuation.IsUniformizer
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) := by
  let target := padicCompletedLevelCompleteDVF p n
  let θ := padicChangedUniformizerThetaValue p u n
  obtain ⟨ϖ, hϖ⟩ :=
    IsDiscreteValuationRing.exists_irreducible target.valuationSubring
  have hval :
      IsDiscreteValuationRing.addVal target.valuationSubring θ =
        IsDiscreteValuationRing.addVal target.valuationSubring ϖ := by
    rw [padicChangedUniformizerThetaValue_addVal,
      IsDiscreteValuationRing.addVal_uniformizer hϖ]
  have hθirreducible : Irreducible θ :=
    ((IsDiscreteValuationRing.addVal_eq_iff_associated θ ϖ).1
      hval).symm.irreducible hϖ
  exact Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := target.valuation) hθirreducible.maximalIdeal_eq

end LubinTate

end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitFixedPoints
section

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

theorem
    rationalRelativeAdeleEmbedding_fixed_of_mem_fixingSubgroup
    {K : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K]
    {N : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (hKN : K ≤ (N :
      IntermediateField ℚ (SeparableClosure ℚ)))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (hσ : σ ∈ K.fixingSubgroup)
    (z : RelativeAdeleRing ℚ K) :
    RelativeIdeleGroup.conjugation ℚ N
        (AlgEquiv.restrictNormalHom N σ)
        (RelativeIdeleGroup.adeleEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) z) =
      RelativeIdeleGroup.adeleEmbedding (K := ℚ) (L := K) (M := N)
        (IntermediateField.inclusion hKN) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
      simp only [RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul,
        RelativeIdeleGroup.conjugation_tmul]
      congr 1
      apply Subtype.ext
      calc
        (((AlgEquiv.restrictNormalHom N σ)
              (IntermediateField.inclusion hKN x) : N) :
            SeparableClosure ℚ) =
            σ ((IntermediateField.inclusion hKN x : N) :
              SeparableClosure ℚ) :=
          AlgEquiv.restrictNormal_commutes σ N
            (IntermediateField.inclusion hKN x)
        _ = σ (x : SeparableClosure ℚ) := rfl
        _ = (x : SeparableClosure ℚ) :=
          (IntermediateField.mem_fixingSubgroup_iff K σ).1
            hσ x.1 x.2
        _ = ((IntermediateField.inclusion hKN x : N) :
            SeparableClosure ℚ) := rfl
  | add x y hx hy =>
      simp only [map_add, hx, hy]

theorem
    rationalRelativeIdeleClassEmbedding_fixed_of_mem_fixingSubgroup
    {K : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K]
    {N : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ)}
    (hKN : K ≤ (N :
      IntermediateField ℚ (SeparableClosure ℚ)))
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (hσ : σ ∈ K.fixingSubgroup)
    (c : RelativeIdeleGroup.ClassGroup ℚ K) :
    σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
        (IntermediateField.inclusion hKN) c =
      RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
        (IntermediateField.inclusion hKN) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup ℚ N)
        ((AlgEquiv.restrictNormalHom N σ) •
          RelativeIdeleGroup.ideleEmbedding (K := ℚ) (L := K) (M := N)
            (IntermediateField.inclusion hKN) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup ℚ N)
        (RelativeIdeleGroup.ideleEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) a)
  apply congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup ℚ N))
  apply Units.ext
  exact
    rationalRelativeAdeleEmbedding_fixed_of_mem_fixingSubgroup
      hKN σ hσ (a : RelativeAdeleRing ℚ K)

theorem rationalIntermediateIdeleClassToDirectLimit_conjugation
    (E : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ E]
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ : E ≃ₐ[ℚ] E)
    (hστ : ∀ x : E,
      ((τ x : E) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    σ • rationalIntermediateIdeleClassToDirectLimit E
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) c) =
      rationalIntermediateIdeleClassToDirectLimit E
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) (τ • c)) := by
  let N : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) :=
    rationalNormalClosure E
  let hEN : E ≤ (N : IntermediateField ℚ (SeparableClosure ℚ)) :=
    IntermediateField.le_normalClosure E
  let : SMul
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (RelativeIdeleGroup.ClassGroup ℚ N) :=
    (rationalAbsoluteGaloisIdeleClassAction
      N).toSMul
  have hconjugation :
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := N)
          (IntermediateField.inclusion hEN) c =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := N)
          (IntermediateField.inclusion hEN)
          (τ • c) :=
    (rationalRelativeIdeleClassEmbedding_conjugation_of_restrict
      hEN σ τ hστ c).symm
  have hlimit_smul
      (d : RelativeIdeleGroup.ClassGroup ℚ N) :
      σ • rationalRelativeIdeleClassToDirectLimit N d =
        rationalRelativeIdeleClassToDirectLimit N
          (σ • d) := by
    exact DirectLimit.smul_def _ _ _
  calc
    σ • rationalIntermediateIdeleClassToDirectLimit E
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) c) =
      σ • rationalRelativeIdeleClassToDirectLimit N
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := N)
          (IntermediateField.inclusion hEN) c) := by
        convert congrArg (fun z => σ • z)
          (rationalIntermediateIdeleClassToDirectLimit_baseChange E c) using 1
        simp only [N, rationalNormalClosure]
        congr 4
    _ = rationalRelativeIdeleClassToDirectLimit N
        (σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := N)
          (IntermediateField.inclusion hEN) c) :=
      hlimit_smul _
    _ = rationalRelativeIdeleClassToDirectLimit N
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := N)
          (IntermediateField.inclusion hEN)
          (τ • c)) :=
      congrArg
        (rationalRelativeIdeleClassToDirectLimit N)
        hconjugation
    _ = rationalIntermediateIdeleClassToDirectLimit E
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) (τ • c)) :=
      by
        convert
          (rationalIntermediateIdeleClassToDirectLimit_baseChange E (τ • c)).symm
            using 1
        simp only [N, rationalNormalClosure]
        congr 4

theorem rationalIntermediateIdeleClassToDirectLimit_ambientAlgEquiv
    {E F : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E] [FiniteDimensional ℚ F]
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (e : E ≃ₐ[ℚ] F)
    (hσe : ∀ x : E,
      ((e x : F) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (c : IdeleClassGroup E) :
    σ • rationalIntermediateIdeleClassToDirectLimit E c =
      rationalIntermediateIdeleClassToDirectLimit F
        (ideleClassCongr e c) := by
  let U :
      FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) :=
    rationalNormalClosure E ⊔ rationalNormalClosure F
  let hEU :
      E ≤ (U : IntermediateField ℚ (SeparableClosure ℚ)) :=
    (IntermediateField.le_normalClosure E).trans le_sup_left
  let hFU :
      F ≤ (U : IntermediateField ℚ (SeparableClosure ℚ)) :=
    (IntermediateField.le_normalClosure F).trans le_sup_right
  let cE : RelativeIdeleGroup.ClassGroup ℚ E :=
    (relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := E)).symm c
  let cF : RelativeIdeleGroup.ClassGroup ℚ F :=
    relativeIdeleClassCongr (K := ℚ) e cE
  let : MulDistribMulAction
      (U ≃ₐ[ℚ] U)
      (RelativeIdeleGroup.ClassGroup ℚ U) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction ℚ U
  let : SMul
      (U ≃ₐ[ℚ] U)
      (RelativeIdeleGroup.ClassGroup ℚ U) :=
    (RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction ℚ U).toSMul
  let : SMul
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (RelativeIdeleGroup.ClassGroup ℚ U) :=
    (rationalAbsoluteGaloisIdeleClassAction U).toSMul
  have hcF :
      relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) cF =
        ideleClassCongr e c := by
    calc
      relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) cF =
        ideleClassCongr e
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E) cE) := by
        simpa only [cF] using
          (relativeIdeleClassBaseChangeMulEquiv_relativeIdeleClassCongr
            e cE)
      _ = ideleClassCongr e c := by
        simp only [cE,
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E)).apply_symm_apply]
  have hE :
      rationalIntermediateIdeleClassToDirectLimit E c =
        rationalRelativeIdeleClassToDirectLimit U
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
            (IntermediateField.inclusion hEU) cE) := by
    calc
      rationalIntermediateIdeleClassToDirectLimit E c =
          rationalIntermediateIdeleClassToDirectLimit E
          (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E) cE) := by
        simp only [cE,
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E)).apply_symm_apply]
      _ =
          rationalIntermediateIdeleClassToDirectLimit
            (U : IntermediateField ℚ (SeparableClosure ℚ))
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := U)
              (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
                (IntermediateField.inclusion hEU) cE)) :=
        (rationalIntermediateIdeleClassToDirectLimit_extension
          hEU cE).symm
      _ =
          rationalRelativeIdeleClassToDirectLimit U
            (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
              (IntermediateField.inclusion hEU) cE) :=
        rationalFiniteGaloisIdeleClassToDirectLimit_baseChange
          U (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
            (IntermediateField.inclusion hEU) cE)
  have hF :
      rationalIntermediateIdeleClassToDirectLimit F
          (ideleClassCongr e c) =
        rationalRelativeIdeleClassToDirectLimit U
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
            (IntermediateField.inclusion hFU) cF) := by
    calc
      rationalIntermediateIdeleClassToDirectLimit F
          (ideleClassCongr e c) =
          rationalIntermediateIdeleClassToDirectLimit F
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := F) cF) := by
        rw [hcF]
      _ =
          rationalIntermediateIdeleClassToDirectLimit
            (U : IntermediateField ℚ (SeparableClosure ℚ))
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := U)
              (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
                (IntermediateField.inclusion hFU) cF)) :=
        (rationalIntermediateIdeleClassToDirectLimit_extension
          hFU cF).symm
      _ =
          rationalRelativeIdeleClassToDirectLimit U
            (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
              (IntermediateField.inclusion hFU) cF) :=
        rationalFiniteGaloisIdeleClassToDirectLimit_baseChange
          U (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
            (IntermediateField.inclusion hFU) cF)
  have hrestricted :
      (AlgEquiv.restrictNormalHom U σ) •
          RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
            (IntermediateField.inclusion hEU) cE =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          ((AlgEquiv.restrictNormalHom U σ).toAlgHom.comp
            (IntermediateField.inclusion hEU)) cE := by
    exact rationalRelativeIdeleClassEmbedding_smul_eq_classEmbedding hEU σ cE
  have hsmul :
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          ((AlgEquiv.restrictNormalHom U σ).toAlgHom.comp
            (IntermediateField.inclusion hEU)) cE := by
    change (AlgEquiv.restrictNormalHom U σ) •
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE =
      RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
        ((AlgEquiv.restrictNormalHom U σ).toAlgHom.comp
          (IntermediateField.inclusion hEU)) cE
    exact hrestricted
  have hclass' :
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
          (IntermediateField.inclusion hFU)
          (relativeIdeleClassCongr (K := ℚ) e cE) := by
    calc
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          ((AlgEquiv.restrictNormalHom U σ).toAlgHom.comp
            (IntermediateField.inclusion hEU)) cE :=
        hsmul
      _ = RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
          (IntermediateField.inclusion hFU)
          (relativeIdeleClassCongr (K := ℚ) e cE) := by
        rw [RelativeIdeleGroup.classEmbedding_relativeIdeleClassCongr]
        apply congrArg
          (fun f : E →ₐ[ℚ] U =>
            RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U) f cE)
        apply AlgHom.ext
        intro x
        apply Subtype.ext
        calc
          (((AlgEquiv.restrictNormalHom U σ).toAlgHom.comp
                (IntermediateField.inclusion hEU)) x :
              SeparableClosure ℚ) =
              σ (x : SeparableClosure ℚ) := by
            exact
              AlgEquiv.restrictNormal_commutes σ U
                (IntermediateField.inclusion hEU x)
          _ = ((e x : F) : SeparableClosure ℚ) :=
            (hσe x).symm
          _ =
              (((IntermediateField.inclusion hFU).comp
                e.toAlgHom) x : U) :=
            rfl
  have hclass :
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
          (IntermediateField.inclusion hFU) cF := by
    simpa only [cF] using hclass'
  have hlimit_smul :
      σ • rationalRelativeIdeleClassToDirectLimit U
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
            (IntermediateField.inclusion hEU) cE) =
        rationalRelativeIdeleClassToDirectLimit U
          (σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
            (IntermediateField.inclusion hEU) cE) := by
    exact DirectLimit.smul_def _ _ _
  calc
    σ • rationalIntermediateIdeleClassToDirectLimit E c =
      σ • rationalRelativeIdeleClassToDirectLimit U
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE) := by
      rw [hE]
    _ = rationalRelativeIdeleClassToDirectLimit U
        (σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) cE) :=
      hlimit_smul
    _ = rationalRelativeIdeleClassToDirectLimit U
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := U)
          (IntermediateField.inclusion hFU) cF) :=
      congrArg (rationalRelativeIdeleClassToDirectLimit U) hclass
    _ = rationalIntermediateIdeleClassToDirectLimit F
        (ideleClassCongr e c) :=
      hF.symm

theorem rationalIntermediateIdeleClassToDirectLimit_fixed
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (c : IdeleClassGroup K)
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (hσ : σ ∈ K.fixingSubgroup) :
    σ • rationalIntermediateIdeleClassToDirectLimit K c =
      rationalIntermediateIdeleClassToDirectLimit K c := by
  let N : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ) :=
    rationalNormalClosure K
  let hKN : K ≤ (N : IntermediateField ℚ (SeparableClosure ℚ)) :=
    IntermediateField.le_normalClosure K
  let : SMul
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (RelativeIdeleGroup.ClassGroup ℚ N) :=
    (rationalAbsoluteGaloisIdeleClassAction
      N).toSMul
  let d : RelativeIdeleGroup.ClassGroup ℚ K :=
    (relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := K)).symm c
  have hd :
      relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K) d = c := by
    simp only [d,
      (relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := K)).apply_symm_apply]
  have hfixed :
      σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) d =
        RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) d :=
    rationalRelativeIdeleClassEmbedding_fixed_of_mem_fixingSubgroup
      hKN σ hσ d
  have hlimit_smul :
      σ • rationalRelativeIdeleClassToDirectLimit N
          (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
            (IntermediateField.inclusion hKN) d) =
        rationalRelativeIdeleClassToDirectLimit N
          (σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
            (IntermediateField.inclusion hKN) d) := by
    exact DirectLimit.smul_def _ _ _
  calc
    σ • rationalIntermediateIdeleClassToDirectLimit K c =
      σ • rationalIntermediateIdeleClassToDirectLimit K
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K) d) := by
        rw [hd]
    _ = σ • rationalRelativeIdeleClassToDirectLimit N
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) d) := by
        convert congrArg (fun z => σ • z)
          (rationalIntermediateIdeleClassToDirectLimit_baseChange K d) using 1
        simp only [N, rationalNormalClosure]
        congr 4
    _ = rationalRelativeIdeleClassToDirectLimit N
        (σ • RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) d) :=
      hlimit_smul
    _ = rationalRelativeIdeleClassToDirectLimit N
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := K) (M := N)
          (IntermediateField.inclusion hKN) d) :=
      congrArg
        (rationalRelativeIdeleClassToDirectLimit N) hfixed
    _ = rationalIntermediateIdeleClassToDirectLimit K
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K) d) :=
      by
        convert
          (rationalIntermediateIdeleClassToDirectLimit_baseChange K d).symm
            using 1
        simp only [N, rationalNormalClosure]
        congr 4
    _ = rationalIntermediateIdeleClassToDirectLimit K c := by
      rw [hd]

theorem rationalIntermediateIdeleClassToDirectLimit_mem_fixed
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K]
    (c : Additive (IdeleClassGroup K)) :
    MonoidHom.toAdditive
        (rationalIntermediateIdeleClassToDirectLimit K) c ∈
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K) := by
  change
    (show rationalIdeleClassRepresentation from
      MonoidHom.toAdditive
        (rationalIntermediateIdeleClassToDirectLimit K) c) ∈
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K)
  rw [KummerTheory.mem_ambientFixedAddSubgroup_iff]
  intro σ
  change
    Additive.ofMul
        (σ.1 •
          rationalIntermediateIdeleClassToDirectLimit K
            (Additive.toMul c)) =
      Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit K
          (Additive.toMul c))
  exact congrArg Additive.ofMul
    (rationalIntermediateIdeleClassToDirectLimit_fixed
      K (Additive.toMul c) σ.1 σ.2)

noncomputable def rationalIntermediateIdeleClassToFixed
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    Additive (IdeleClassGroup K) →+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K) :=
  (MonoidHom.toAdditive
      (rationalIntermediateIdeleClassToDirectLimit K)).codRestrict
    (KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation
      (RamificationTheory.closedFixingSubgroup
        ℚ (SeparableClosure ℚ) K))
    (rationalIntermediateIdeleClassToDirectLimit_mem_fixed K)

theorem rationalIntermediateIdeleClassToFixed_injective
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    Function.Injective
      (rationalIntermediateIdeleClassToFixed K) := by
  intro a b hab
  have hlim :
      rationalIntermediateIdeleClassToDirectLimit K
          (Additive.toMul a) =
        rationalIntermediateIdeleClassToDirectLimit K
          (Additive.toMul b) := by
    exact congrArg
      (fun z :
          KummerTheory.ambientFixedAddSubgroup
            rationalIdeleClassRepresentation
            (RamificationTheory.closedFixingSubgroup
              ℚ (SeparableClosure ℚ) K) =>
        Additive.toMul
          (z.1 : (rationalIdeleClassRepresentation).V))
      hab
  have hnormal :
      rationalIntermediateIdeleClassToNormalClosure K
          (Additive.toMul a) =
        rationalIntermediateIdeleClassToNormalClosure K
          (Additive.toMul b) :=
    (rationalRelativeIdeleClassToDirectLimit_injective
      (rationalNormalClosure K)) hlim
  have hrelative :
      (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K)).symm (Additive.toMul a) =
        (relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := K)).symm (Additive.toMul b) :=
    (rationalRelativeIdeleClassEmbedding_injective
      (IntermediateField.le_normalClosure K)) hnormal
  apply Additive.toMul.injective
  exact
    (relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := K)).symm.injective hrelative

theorem rationalIntermediateIdeleClassToFixed_surjective
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    Function.Surjective
      (rationalIntermediateIdeleClassToFixed K) := by
  intro x
  let z : rationalIdeleClassDirectLimit :=
    Additive.toMul
      (x.1 : (rationalIdeleClassRepresentation).V)
  have hz_fixed
      (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
      (hσ : σ ∈ K.fixingSubgroup) :
      σ • z = z := by
    have hfixed := x.2 ⟨σ, hσ⟩
    change Additive.ofMul (σ • z) = Additive.ofMul z at hfixed
    exact Additive.ofMul.injective hfixed
  obtain ⟨q, hqz⟩ :=
    rationalDirectLimit_fixed_exists_ideleClass
      K z hz_fixed
  refine ⟨Additive.ofMul q, ?_⟩
  apply Subtype.ext
  change
    (show rationalIdeleClassRepresentation from
      Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit K q)) =
      x.1
  rw [hqz]
  exact
    ofMul_toMul
      (x.1 : Additive rationalIdeleClassDirectLimit)

noncomputable def rationalIdeleClassEquivFixed
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ K] :
    Additive (IdeleClassGroup K) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) K) :=
  AddEquiv.ofBijective
    (rationalIntermediateIdeleClassToFixed K)
    ⟨rationalIntermediateIdeleClassToFixed_injective K,
      rationalIntermediateIdeleClassToFixed_surjective K⟩

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ValuedFieldTheory.Valuation.DiscreteValuationField.AmbientUniformizer
section
namespace ValuationTheory

noncomputable section

universe u v w x y z

namespace DiscreteValuationField
namespace ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

noncomputable def valuationSubringMapOfIsEquivComap
    {M : Type y} [Field M]
    {GammaL : Type x} {GammaM : Type z}
    [LinearOrderedCommGroupWithZero GammaL]
    [LinearOrderedCommGroupWithZero GammaM]
    (vL : Valuation L GammaL)
    (vM : Valuation M GammaM)
    (ι : L →+* M)
    (hEquiv : vL.IsEquiv (vM.comap ι)) :
    vL.valuationSubring →+* vM.valuationSubring where
  toFun a :=
    ⟨ι (a : L), by
      have ha :
          vL (a : L) ≤ vL 1 :=
        by
          rw [map_one]
          exact a.property
      have hcomap :=
        (hEquiv.le_iff_le
          (x := (a : L)) (y := (1 : L))).1 ha
      change vM (ι (a : L)) ≤ 1
      simpa only [Valuation.comap_apply, map_one] using hcomap⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    simp
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' a b := by
    apply Subtype.ext
    simp

@[simp]
theorem valuationSubringMapOfIsEquivComap_apply
    {M : Type y} [Field M]
    {GammaL : Type x} {GammaM : Type z}
    [LinearOrderedCommGroupWithZero GammaL]
    [LinearOrderedCommGroupWithZero GammaM]
    (vL : Valuation L GammaL)
    (vM : Valuation M GammaM)
    (ι : L →+* M)
    (hEquiv : vL.IsEquiv (vM.comap ι))
    (a : vL.valuationSubring) :
    ((valuationSubringMapOfIsEquivComap vL vM ι hEquiv a :
      vM.valuationSubring) : M) =
      ι (a : L) :=
  rfl

theorem valuationSubringMapOfIsEquivComap_isLocalHom
    {M : Type y} [Field M]
    {GammaL : Type x} {GammaM : Type z}
    [LinearOrderedCommGroupWithZero GammaL]
    [LinearOrderedCommGroupWithZero GammaM]
    (vL : Valuation L GammaL)
    (vM : Valuation M GammaM)
    (ι : L →+* M)
    (hEquiv : vL.IsEquiv (vM.comap ι)) :
    IsLocalHom
      (valuationSubringMapOfIsEquivComap vL vM ι hEquiv) := by
  let f := valuationSubringMapOfIsEquivComap vL vM ι hEquiv
  apply ((IsLocalRing.local_hom_TFAE f).out 2 1).mp
  rintro _ ⟨a, ha, rfl⟩
  have haVal : vL (a : L) < 1 :=
    (Valuation.mem_maximalIdeal_iff (v := vL)).1 ha
  have hlt :=
    (hEquiv.lt_iff_lt
      (x := (a : L)) (y := (1 : L))).1
      (by
        rw [map_one]
        exact haVal)
  exact (Valuation.mem_maximalIdeal_iff (v := vM)).2 <| by
    simpa only [f, valuationSubringMapOfIsEquivComap_apply,
      Valuation.comap_apply, map_one] using hlt

noncomputable def residueFieldMapOfIsEquivComap
    {M : Type y} [Field M]
    {GammaL : Type x} {GammaM : Type z}
    [LinearOrderedCommGroupWithZero GammaL]
    [LinearOrderedCommGroupWithZero GammaM]
    (vL : Valuation L GammaL)
    (vM : Valuation M GammaM)
    (ι : L →+* M)
    (hEquiv : vL.IsEquiv (vM.comap ι)) :
    IsLocalRing.ResidueField vL.valuationSubring →+*
      IsLocalRing.ResidueField vM.valuationSubring := by
  letI :
      IsLocalHom
        (valuationSubringMapOfIsEquivComap vL vM ι hEquiv) :=
    valuationSubringMapOfIsEquivComap_isLocalHom vL vM ι hEquiv
  exact
    IsLocalRing.ResidueField.map
      (valuationSubringMapOfIsEquivComap vL vM ι hEquiv)

theorem residueFieldMapOfIsEquivComap_mapEquiv
    {M : Type y} [Field M]
    {GammaL : Type x} {GammaM : Type z}
    [LinearOrderedCommGroupWithZero GammaL]
    [LinearOrderedCommGroupWithZero GammaM]
    (vL : Valuation L GammaL)
    (vM : Valuation M GammaM)
    (ι : L →+* M)
    (hEquiv : vL.IsEquiv (vM.comap ι))
    (σL : vL.valuationSubring ≃+* vL.valuationSubring)
    (σM : vM.valuationSubring ≃+* vM.valuationSubring)
    (hcompat :
      ∀ a : vL.valuationSubring,
        valuationSubringMapOfIsEquivComap vL vM ι hEquiv (σL a) =
          σM
            (valuationSubringMapOfIsEquivComap
              vL vM ι hEquiv a))
    (a : IsLocalRing.ResidueField vL.valuationSubring) :
    residueFieldMapOfIsEquivComap vL vM ι hEquiv
        (IsLocalRing.ResidueField.mapEquiv σL a) =
      IsLocalRing.ResidueField.mapEquiv σM
        (residueFieldMapOfIsEquivComap vL vM ι hEquiv a) := by
  let :
      IsLocalHom
        (valuationSubringMapOfIsEquivComap vL vM ι hEquiv) :=
    valuationSubringMapOfIsEquivComap_isLocalHom vL vM ι hEquiv
  let : IsLocalHom σL.toRingHom :=
    IsLocalHom.of_surjective σL.toRingHom σL.surjective
  let : IsLocalHom σM.toRingHom :=
    IsLocalHom.of_surjective σM.toRingHom σM.surjective
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  change
    IsLocalRing.ResidueField.map
        (valuationSubringMapOfIsEquivComap vL vM ι hEquiv)
        (IsLocalRing.ResidueField.map σL.toRingHom
          (IsLocalRing.residue vL.valuationSubring b)) =
      IsLocalRing.ResidueField.map σM.toRingHom
        (IsLocalRing.ResidueField.map
          (valuationSubringMapOfIsEquivComap vL vM ι hEquiv)
          (IsLocalRing.residue vL.valuationSubring b))
  simp only [IsLocalRing.ResidueField.map_residue]
  exact congrArg
    (IsLocalRing.residue vM.valuationSubring)
    (hcompat b)

theorem isUniformizer_of_ambient_image_isUniformizer
    {M : Type y} [Field M]
    (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
    (ambient : CompleteDVF.{y, z} M)
    [base.valuation.HasExtension target.valuation]
    (ι : L →+* M)
    [base.valuation.HasExtension (ambient.valuation.comap ι)]
    {π : L} (hπ : ambient.valuation.IsUniformizer (ι π)) :
    target.valuation.IsUniformizer π := by
  have hEquiv :
      target.valuation.IsEquiv (ambient.valuation.comap ι) :=
    valuation_isEquiv_of_finite_separable base target
      (ambient.valuation.comap ι)
  have hπ_target_lt : target.valuation π < 1 := by
    have hπ_comap_lt :
        (ambient.valuation.comap ι) π <
          (ambient.valuation.comap ι) 1 := by
      simpa using hπ.val_lt_one
    simpa using
      (hEquiv.lt_iff_lt (x := π) (y := (1 : L))).2 hπ_comap_lt
  let πtarget : target.valuationSubring :=
    ⟨π, hπ_target_lt.le⟩
  have hmaximal :
      target.maximalIdeal =
        Ideal.span ({πtarget} : Set target.valuationSubring) := by
    apply le_antisymm
    · intro a ha
      have ha_target_lt : target.valuation (a : L) < 1 :=
        (Valuation.mem_maximalIdeal_iff
          (v := target.valuation)).1 ha
      have ha_ambient_lt : ambient.valuation (ι (a : L)) < 1 := by
        have ha_comap_lt :
            (ambient.valuation.comap ι) (a : L) <
              (ambient.valuation.comap ι) 1 :=
          (hEquiv.lt_iff_lt (x := (a : L)) (y := (1 : L))).1
            (by simpa using ha_target_lt)
        simpa using ha_comap_lt
      let aambient : ambient.valuationSubring :=
        ⟨ι (a : L), ha_ambient_lt.le⟩
      let πambient : ambient.valuationSubring :=
        ⟨ι π, hπ.val_lt_one.le⟩
      have ha_ambient_maximal :
          aambient ∈ ambient.maximalIdeal :=
        (Valuation.mem_maximalIdeal_iff
          (v := ambient.valuation)).2 ha_ambient_lt
      have hπambient :
          ambient.valuation.IsUniformizer (πambient : M) := by
        simpa [πambient] using hπ
      rw [ambient.maximalIdeal_eq_span_uniformizer hπambient,
        Ideal.mem_span_singleton] at ha_ambient_maximal
      obtain ⟨c, hc⟩ := ha_ambient_maximal
      have hc_field :
          ι (a : L) = ι π * (c : M) := by
        simpa [aambient, πambient] using
          congrArg
            (fun t : ambient.valuationSubring => (t : M)) hc
      have hπ_ne : π ≠ 0 := by
        intro hzero
        apply hπ.ne_zero
        simp [hzero]
      have hc_eq :
          (c : M) = ι (π⁻¹ * (a : L)) := by
        apply mul_left_cancel₀ hπ.ne_zero
        calc
          ι π * (c : M) = ι (a : L) := hc_field.symm
          _ = ι (π * (π⁻¹ * (a : L))) := by
            congr 1
            rw [← mul_assoc, mul_inv_cancel₀ hπ_ne, one_mul]
          _ = ι π * ι (π⁻¹ * (a : L)) := by
            rw [map_mul]
      have hquotient_comap :
          (ambient.valuation.comap ι) (π⁻¹ * (a : L)) ≤
            (ambient.valuation.comap ι) 1 := by
        have hquotient_ambient :
            ambient.valuation (ι (π⁻¹ * (a : L))) ≤ 1 := by
          rw [← hc_eq]
          exact c.property
        simpa using hquotient_ambient
      have hquotient_target :
          target.valuation (π⁻¹ * (a : L)) ≤ 1 := by
        have hle :=
          (hEquiv.le_iff_le
            (x := π⁻¹ * (a : L)) (y := (1 : L))).2
            hquotient_comap
        simpa using hle
      let quotient : target.valuationSubring :=
        ⟨π⁻¹ * (a : L), hquotient_target⟩
      rw [Ideal.mem_span_singleton]
      refine ⟨quotient, ?_⟩
      apply Subtype.ext
      change (a : L) = π * (π⁻¹ * (a : L))
      rw [← mul_assoc, mul_inv_cancel₀ hπ_ne, one_mul]
    · rw [Ideal.span_le]
      intro a ha
      have ha_eq : a = πtarget := by
        simpa using ha
      subst a
      exact
        (Valuation.mem_maximalIdeal_iff
          (v := target.valuation)).2
          (by simpa [πtarget] using hπ_target_lt)
  have hπtarget :
      target.valuation.IsUniformizer (πtarget : L) :=
    target.valuation.isUniformizer_of_maximalIdeal_eq_span hmaximal
  simpa [πtarget] using hπtarget

end ValuedExtension
end DiscreteValuationField
end
end ValuationTheory
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PowerClassFiniteness
section
noncomputable section

namespace LocalFieldTheory

open scoped ValuativeRel
open LocalFieldTheory.DiscreteValuationField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem finite_nthPowerQuotient_of_natCast_ne_zero
    (n : ℕ) (hnK : (n : K) ≠ 0) :
    Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) := by
  have hn : n ≠ 0 := by
    intro hn
    apply hnK
    simp [hn]
  let : NeZero n := ⟨hn⟩
  let v := localIntegerValuation K
  let F : LocalFieldTheory.DiscreteValuationField.LocalField K :=
    LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation v
  rcases CharP.exists' K with hcharZero | ⟨p, hp, hcharP⟩
  · let : CharZero K := hcharZero
    let :
        LocalFieldTheory.DiscreteValuationField.LocalField.MixedWithZeroValuationContext v :=
      LocalFieldTheory.DiscreteValuationField.LocalField.mixedWithZeroValuationContext v
    let d := Module.finrank ℚ_[F.residueCharacteristic] K
    obtain ⟨a, e⟩ :=
      LocalFieldTheory.DiscreteValuationField.LocalField.chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
        v (localIntegerValuation_surjective K)
    let U1 :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
        F.toCompleteDVF 1
    let A :=
      ZMod (F.residueCharacteristic ^ a) ×
        (Fin d → ℤ_[F.residueCharacteristic])
    let : Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) := by
      infer_instance
    let emul : U1 ≃* Multiplicative A := by
      letI valuedK : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      letI : TopologicalSpace K := valuedK.toTopologicalSpace
      exact e.symm.toMulEquiv
    let : Finite (U1 ⧸ (powMonoidHom n : U1 →* U1).range) :=
      LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv U1 (Multiplicative A) n
        emul
    let hex := F.toCompleteDVF.exists_uniformizer
    let π := Classical.choose hex
    have hπ :
        F.toCompleteDVF.valuation.IsUniformizer (π : K) :=
      Classical.choose_spec hex
    exact
      LocalFieldTheory.DiscreteValuationField.finite_fieldUnits_nthPowerQuotient_of_finite_principalUnits
        F.toCompleteDVF hπ n
  · let : CharP K p := hcharP
    have hpne : p ≠ 0 := hp.out.ne_zero
    have hres : F.residueCharacteristic = p :=
      F.residueCharacteristic_eq_of_charP p hpne
    let : CharP K F.residueCharacteristic := by
      rw [hres]
      infer_instance
    have hpn : ¬ F.residueCharacteristic ∣ n := by
      intro hdiv
      apply hnK
      exact (CharP.cast_eq_zero_iff K F.residueCharacteristic n).2 hdiv
    let : Fact (Nat.Coprime n F.residueCharacteristic) :=
      ⟨(F.residueCharacteristic_prime.coprime_iff_not_dvd.mpr hpn).symm⟩
    let valuedK : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let e :=
      LocalFieldTheory.DiscreteValuationField.LocalField.chosenFirstPrincipalUnitStructure_equalCharacteristic
        v
    let U1 :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
        F.toCompleteDVF 1
    let A := ℕ → ℤ_[F.residueCharacteristic]
    let : Finite (A ⧸ LocalFieldTheory.nsmulAddSubgroup A n) := by
      infer_instance
    let emul : U1 ≃* Multiplicative A := by
      letI : TopologicalSpace K := valuedK.toTopologicalSpace
      exact e.symm.toMulEquiv
    let : Finite (U1 ⧸ (powMonoidHom n : U1 →* U1).range) :=
      LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv U1 (Multiplicative A) n
        emul
    let hex := F.toCompleteDVF.exists_uniformizer
    let π := Classical.choose hex
    have hπ :
        F.toCompleteDVF.valuation.IsUniformizer (π : K) :=
      Classical.choose_spec hex
    exact
      LocalFieldTheory.DiscreteValuationField.finite_fieldUnits_nthPowerQuotient_of_finite_principalUnits
        F.toCompleteDVF hπ n

end LocalFieldTheory

end
end


-- ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitAbstractFixedField
section
noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open CyclicCohomology

noncomputable local instance rationalAbstractFixedFieldFiniteDimensional
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] :
    FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) :=
  LocalClassFieldTheory.abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K hfinite

noncomputable local instance rationalAbstractFixedFieldNumberField
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] :
    NumberField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) :=
  NumberField.of_module_finite ℚ _

noncomputable def rationalIdeleClassEquivBaseFixed :
    Additive (IdeleClassGroup ℚ) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation
        (baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) := by
  let B := (⊥ :
    IntermediateField ℚ (SeparableClosure ℚ))
  letI : FiniteDimensional ℚ B :=
    (IntermediateField.botEquiv
      ℚ (SeparableClosure ℚ)).symm.toLinearEquiv.finiteDimensional
  letI : NumberField B :=
    NumberField.of_module_finite ℚ B
  let e : ℚ ≃ₐ[ℚ] B :=
    (IntermediateField.botEquiv
      ℚ (SeparableClosure ℚ)).symm
  let hB :
      RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) B =
        baseField
          (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
    LocalClassFieldTheory.closedFixingSubgroup_bot_eq_baseField
      ℚ (SeparableClosure ℚ)
  exact
    (MulEquiv.toAdditive
      (ideleClassCongr e)).trans
        ((rationalIdeleClassEquivFixed B).trans
          (AddEquiv.addSubgroupCongr
            (congrArg
              (KummerTheory.ambientFixedAddSubgroup
                rationalIdeleClassRepresentation)
              hB)))

theorem rationalIdeleClassEquivFixed_extension_coe
    {F E : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ F] [FiniteDimensional ℚ E]
    (hFE : F ≤ E)
    (c : RelativeIdeleGroup.ClassGroup ℚ F) :
    (rationalIdeleClassEquivFixed E
        (Additive.ofMul
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E)
            (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := E)
              (IntermediateField.inclusion hFE) c)))).1 =
      (rationalIdeleClassEquivFixed F
        (Additive.ofMul
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) c))).1 := by
  change
    Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit E
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E)
            (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := E)
              (IntermediateField.inclusion hFE) c))) =
      Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit F
          (relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) c))
  exact congrArg Additive.ofMul
    (rationalIntermediateIdeleClassToDirectLimit_extension hFE c)

theorem rationalIdeleClassEquivBaseFixed_coe
    (E : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    (c : IdeleClassGroup ℚ) :
    (rationalIdeleClassEquivBaseFixed
        (Additive.ofMul c)).1 =
      Additive.ofMul
        (rationalRelativeIdeleClassToDirectLimit E
          (RelativeIdeleGroup.classInclusion ℚ E c)) := by
  let B := (⊥ :
    IntermediateField ℚ (SeparableClosure ℚ))
  let : FiniteDimensional ℚ B :=
    (IntermediateField.botEquiv
      ℚ (SeparableClosure ℚ)).symm.toLinearEquiv.finiteDimensional
  let : NumberField B :=
    NumberField.of_module_finite ℚ B
  let e : ℚ ≃ₐ[ℚ] B :=
    (IntermediateField.botEquiv
      ℚ (SeparableClosure ℚ)).symm
  let hBE :
      B ≤ (E : IntermediateField ℚ (SeparableClosure ℚ)) :=
    bot_le
  let cB : RelativeIdeleGroup.ClassGroup ℚ B :=
    RelativeIdeleGroup.classInclusion ℚ B c
  have hbaseChange :
      relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := B) cB =
        ideleClassCongr e c := by
    calc
      relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := B) cB =
          ideleClassExtension ℚ B c := by
        simpa only [cB] using
          (relativeIdeleClassBaseChangeMulEquiv_classInclusion
            (K := ℚ) (L := B) c)
      _ = ideleClassCongr e c :=
        DFunLike.congr_fun
          (rationalIdeleClassExtension_eq_ideleClassCongr e) c
  have hclassEmbedding :
      RelativeIdeleGroup.classEmbedding (K := ℚ) (L := B) (M := E)
          (IntermediateField.inclusion hBE) cB =
        RelativeIdeleGroup.classInclusion ℚ E c := by
    simpa only [cB] using
      (rationalRelativeIdeleClassEmbedding_classInclusion hBE c)
  have h0 :
      (rationalIdeleClassEquivBaseFixed (Additive.ofMul c)).1 =
        (rationalIdeleClassEquivFixed B
          (Additive.ofMul (ideleClassCongr e c))).1 := by
    rfl
  have h1 :
      (rationalIdeleClassEquivFixed B
          (Additive.ofMul (ideleClassCongr e c))).1 =
        (rationalIdeleClassEquivFixed B
          (Additive.ofMul
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := B) cB))).1 :=
    congrArg
      (fun x : IdeleClassGroup B =>
        (rationalIdeleClassEquivFixed B (Additive.ofMul x)).1)
      hbaseChange.symm
  have h2 :
      (rationalIdeleClassEquivFixed B
          (Additive.ofMul
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := B) cB))).1 =
        (rationalIdeleClassEquivFixed E
          (Additive.ofMul
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E)
              (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := B) (M := E)
                (IntermediateField.inclusion hBE) cB)))).1 :=
    (rationalIdeleClassEquivFixed_extension_coe hBE cB).symm
  have h3 :
      (rationalIdeleClassEquivFixed E
          (Additive.ofMul
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E)
              (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := B) (M := E)
                (IntermediateField.inclusion hBE) cB)))).1 =
        Additive.ofMul
          (rationalIntermediateIdeleClassToDirectLimit E
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E)
              (RelativeIdeleGroup.classInclusion ℚ E c))) := by
    change
      Additive.ofMul
          (rationalIntermediateIdeleClassToDirectLimit E
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E)
              (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := B) (M := E)
                (IntermediateField.inclusion hBE) cB))) = _
    rw [hclassEmbedding]
  have h4 :
      Additive.ofMul
          (rationalIntermediateIdeleClassToDirectLimit E
            (relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E)
              (RelativeIdeleGroup.classInclusion ℚ E c))) =
        Additive.ofMul
          (rationalRelativeIdeleClassToDirectLimit E
            (RelativeIdeleGroup.classInclusion ℚ E c)) :=
    congrArg Additive.ofMul
      (rationalFiniteGaloisIdeleClassToDirectLimit_baseChange
        E (RelativeIdeleGroup.classInclusion ℚ E c))
  exact Eq.trans h0 (Eq.trans h1 (Eq.trans h2 (Eq.trans h3 h4)))

private noncomputable instance
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] :
    NumberField
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) := by
  let : FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hfinite
  exact
    NumberField.of_module_finite ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K)

noncomputable def rationalAbstractFixedFieldIdeleClassEquivFixed
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] :
    Additive
        (IdeleClassGroup
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) K)) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K := by
  letI : FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hfinite
  have hclosed :
      RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) K) =
        K :=
    LocalClassFieldTheory.closedFixingSubgroup_abstractFixedField_eq
      ℚ (SeparableClosure ℚ) K
  exact
    (rationalIdeleClassEquivFixed
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K)).trans
      (AddEquiv.addSubgroupCongr
        (congrArg
          (KummerTheory.ambientFixedAddSubgroup
            rationalIdeleClassRepresentation)
          hclosed))

@[simp]
theorem rationalAbstractFixedFieldIdeleClassEquivFixed_coe
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    (c : Additive
      (IdeleClassGroup
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) K))) :
    (rationalAbstractFixedFieldIdeleClassEquivFixed K c).1 =
      (rationalIdeleClassEquivFixed
        (LocalClassFieldTheory.abstractFixedField
          ℚ (SeparableClosure ℚ) K) c).1 := by
  let : FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) K) :=
    LocalClassFieldTheory.abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hfinite
  rfl

noncomputable def
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK)]
    [NumberField
      (LocalClassFieldTheory.abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK)] :
    Additive
        (IdeleClassGroup
          (LocalClassFieldTheory.abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) hLK)) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation L := by
  let E :=
    LocalClassFieldTheory.abstractRelativeFixedField
      ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (LocalClassFieldTheory.abstractFixedField
        ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  let hclosed :
      RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ) (E.restrictScalars ℚ) =
        L := by
    change
      RamificationTheory.closedFixingSubgroup
          ℚ (SeparableClosure ℚ)
          (LocalClassFieldTheory.abstractFixedField
            ℚ (SeparableClosure ℚ) L) =
        L
    exact
      LocalClassFieldTheory.closedFixingSubgroup_abstractFixedField_eq
        ℚ (SeparableClosure ℚ) L
  exact
    (rationalIdeleClassEquivFixed
      (E.restrictScalars ℚ)).trans
      (AddEquiv.addSubgroupCongr
        (congrArg
          (KummerTheory.ambientFixedAddSubgroup
            rationalIdeleClassRepresentation)
          hclosed))

end Reciprocity
end GlobalClassFieldTheory
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.InfinitePlaceTensorNorm
section
open scoped NumberField TensorProduct NumberField.LiesOver
open NumberField

noncomputable section

open LocalClassFieldTheory

open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]

private theorem relativeCompletionAgreement {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ) [w.LiesOver v]
    (h : AbsoluteValue.Extends v w) :
    AbsoluteValue.completionAlgebra v w h = AbsoluteValue.Completion.algebraOfLiesOver v w := by
  apply Algebra.algebra_ext
  intro r
  letI := AbsoluteValue.Completion.algebraOfLiesOver v w
  rw [show @algebraMap v.Completion w.Completion _ _ (AbsoluteValue.Completion.algebraOfLiesOver v w) = AbsoluteValue.Completion.map v w from AbsoluteValue.Completion.algebraMap_eq_of_liesOver v w]
  apply congrFun (a := r) (f := ⇑(AbsoluteValue.completionMap v w h)) (g := ⇑(AbsoluteValue.Completion.map v w))
  apply AbsoluteValue.Completion.ext
    (AbsoluteValue.completionMap_isometry v w h).continuous (AbsoluteValue.Completion.continuous_map v w)
  intro x
  change AbsoluteValue.completionMap v w h (x : v.Completion) = AbsoluteValue.Completion.map v w _
  rw [AbsoluteValue.Completion.map_coe]
  have hbase : (x : v.Completion) = algebraMap K v.Completion x.ofAbs := by
    rw [AbsoluteValue.Completion.algebraMap_def]
    rfl
  rw [hbase, AbsoluteValue.completionMap_coe, AbsoluteValue.toCompletion_apply]
  rfl

theorem infiniteTensorNormSubgroup_eq_localNormSubgroup
    (v : InfinitePlace K) (w : InfinitePlace L)
    (hw : w.comap (algebraMap K L) = v) :
    let : w.1.LiesOver v.1 :=
      ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
    infiniteTensorNormSubgroup (K := K) (L := L) v =
      localNormSubgroup v.Completion w.Completion := by
  let : w.1.LiesOver v.1 :=
    ⟨congrArg (fun q : InfinitePlace K => q.1) hw⟩
  let u :=
    infinitePlaceAbsoluteValueExtension v w hw
  let hL :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) u.1
  let : SMul K u.1.Completion :=
    hL.toSMul
  let : Algebra v.1.Completion u.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 u.1 u.2
  let : Algebra v.1.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra v.1 w.1
      (infinitePlaceAbsoluteValueExtension v w hw).2
  let E :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion v.1 u
  let : Module.Finite v.1.Completion E :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
      v.1 v.isNontrivial u
  let eVField :
      v.Completion ≃+* v.1.Completion :=
    (infinitePlaceCompletionAlgEquiv
      (K := K) v).toRingEquiv
  let eWField :
      w.Completion ≃+* w.1.Completion :=
    (infinitePlaceCompletionAlgEquiv
      (K := L) w).toRingEquiv
  let eVUnits :
      v.Completionˣ ≃* v.1.Completionˣ :=
    Units.mapEquiv eVField.toMulEquiv
  let eTensorUnits :
      (v.Completion ⊗[K] L)ˣ ≃*
        (LocalTensorAlgebra (L := L) v.1)ˣ :=
    infinitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v
  have hTensorNorm
      (z : (v.Completion ⊗[K] L)ˣ) :
      eVUnits
          (infiniteTensorDetNorm
            (K := K) (L := L) v z) =
        localTensorDetNorm
          (K := K) (L := L) v.1
          (eTensorUnits z) := by
    apply Units.ext
    change
      eVField
          (Algebra.norm v.Completion
            (z : v.Completion ⊗[K] L)) =
        Algebra.norm v.1.Completion
          (infinitePlaceLocalTensorAlgEquiv
            (K := K) (L := L) v
            (z : v.Completion ⊗[K] L))
    exact
      map_norm_tensorProduct_baseChange
        (K := K) (L := L)
        (infinitePlaceCompletionAlgEquiv
          (K := K) v).toAlgHom
        (z : v.Completion ⊗[K] L)
  have hTensorTransport :
      infiniteTensorNormSubgroup
          (K := K) (L := L) v =
        (localTensorNormSubgroup
          (K := K) (L := L) v.1).map
            eVUnits.symm.toMonoidHom := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine
        ⟨localTensorDetNorm
            (K := K) (L := L) v.1
            (eTensorUnits z),
          ⟨eTensorUnits z, rfl⟩, ?_⟩
      apply eVUnits.injective
      change
        eVUnits
            (eVUnits.symm
              (localTensorDetNorm
                (K := K) (L := L) v.1
                (eTensorUnits z))) =
          eVUnits
            (infiniteTensorDetNorm
              (K := K) (L := L) v z)
      rw [eVUnits.apply_symm_apply]
      exact (hTensorNorm z).symm
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨eTensorUnits.symm z, ?_⟩
      apply eVUnits.injective
      change
        eVUnits
            (infiniteTensorDetNorm
              (K := K) (L := L) v
              (eTensorUnits.symm z)) =
          eVUnits
            (eVUnits.symm
              (localTensorDetNorm
                (K := K) (L := L) v.1 z))
      rw [hTensorNorm, eTensorUnits.apply_symm_apply,
        eVUnits.apply_symm_apply]
  let eLocalized :
      E ≃ₐ[v.1.Completion] w.1.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
      v.1 v.isNontrivial u
  let eBase :
      v.1.Completion ≃+* v.Completion :=
    eVField.symm
  let eExtension :
      E ≃+* w.Completion :=
    eLocalized.toRingEquiv.trans eWField.symm
  have hCompatible :
      RingHom.comp
          (algebraMap v.Completion w.Completion)
          eBase =
        RingHom.comp eExtension
          (algebraMap v.1.Completion E) := by
    have hWrapperCompletionSymm :=
      ringEquiv_compat_symm
        eVField eWField (by
          simpa [u, infinitePlaceAbsoluteValueExtension,
            eVField, eWField] using
            (infinitePlaceCompletionAlgEquiv_algebraMap
              (K := K) (L := L) v w hw))
    apply RingHom.ext
    intro x
    change
      algebraMap v.Completion w.Completion
          (eVField.symm x) =
        eWField.symm
          (eLocalized
            (algebraMap v.1.Completion E x))
    rw [eLocalized.commutes]
    exact
      DFunLike.congr_fun hWrapperCompletionSymm x
  have hNormTransport :
      (localNormSubgroup
          v.1.Completion E).map
            eVUnits.symm.toMonoidHom =
        localNormSubgroup
          v.Completion w.Completion := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine
        ⟨Units.mapEquiv
            eExtension.toMulEquiv z, ?_⟩
      simpa [eBase, eVUnits] using
        (normUnits_map_ringEquiv
          eBase eExtension hCompatible z).symm
    · rintro ⟨z, rfl⟩
      refine
        ⟨normUnits v.1.Completion E
            ((Units.mapEquiv
              eExtension.toMulEquiv).symm z),
          ⟨(Units.mapEquiv
              eExtension.toMulEquiv).symm z, rfl⟩,
          ?_⟩
      have hTransport :=
        normUnits_map_ringEquiv
          eBase eExtension hCompatible
          ((Units.mapEquiv
            eExtension.toMulEquiv).symm z)
      rw [(Units.mapEquiv
        eExtension.toMulEquiv).apply_symm_apply] at hTransport
      simpa [eBase, eVUnits] using hTransport
  rw [hTensorTransport,
    localTensorNormSubgroup_eq_localNormSubgroup
      (K := K) (L := L) v.1 u v.isNontrivial]
  dsimp only
  convert hNormTransport using 1
  congr 2
  exact (relativeCompletionAgreement v.1 w.1 (infinitePlaceAbsoluteValueExtension v w hw).2).symm
end
end


-- GaloisCohomology.Kummer.Concrete.LocalMaximalKummerExtension
section
noncomputable section

universe v

namespace KummerTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem finite_maximalRestrictedRadicalQuotient
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0) :
    Finite (RestrictedRadicalQuotient n (maximalKummerSubgroup K n)) := by
  let _ : Finite (Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) :=
    LocalFieldTheory.finite_nthPowerQuotient_of_natCast_ne_zero
      K (n : ℕ) hnK
  exact Finite.of_equiv
    (Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range)
    (maximalRestrictedRadicalQuotientEquiv K n).toEquiv

variable {Omega : Type v} [Field Omega] [Algebra K Omega] [IsSepClosure K Omega]

theorem maximalKummerRadicalExtension_finiteDimensional
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    FiniteDimensional K
      (kummerRadicalExtension (K := K) (Omega := Omega) n
        (maximalKummerSubgroup K n).1) := by
  let Delta := maximalKummerSubgroup K n
  let E := kummerRadicalExtension (K := K) (Omega := Omega) n Delta.1
  let R := RestrictedRadicalQuotient n Delta
  let M := nthRootsSubgroup E (n : ℕ)
  let _ : IsGalois K E :=
    kummerRadicalExtension_isGalois (K := K) (Omega := Omega) n Delta.1
  let _ : Finite R := finite_maximalRestrictedRadicalQuotient K n hnK
  let _ : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  let _ : Fintype M := nthRootsSubgroupFintype E (n : ℕ)
  let _ : Finite (R →* M) :=
    Finite.of_injective (fun chi : R →* M => (chi : R → M))
      DFunLike.coe_injective
  let e := kummerRadicalExtensionRestrictedTransposeMulEquiv
    (K := K) (Omega := Omega) n hnK hmu Delta
  let _ : Finite Gal(E/K) := Finite.of_equiv (R →* M) e.symm.toEquiv
  exact IsGalois.finiteDimensional_of_finite K E

end KummerTheory

end
end


-- ClassFieldTheory.LubinTate.Padic.CompletedResidueFrobenius
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ResidueField
open ValuationTheory.DiscreteValuationField.ValuedExtension

theorem padicCompletedLevel_residueDegree_eq_one
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    residueDegree
        (padicCompletedUnramifiedCompleteDVF p).toDVF
        (padicCompletedLevelCompleteDVF p n).toDVF = 1 := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let E := padicCompletedLevelField p n
  let : IsScalarTower base.valuationSubring
      target.valuationSubring E :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact
    (residueDegree_eq_one_iff_ramificationIndex_eq_degree_of_finite_separable
      base target).2
      (by
        simpa only [base, target] using
          padicCompletedLevel_ramificationIndex_eq_degree p n)

theorem padicCompletedLevel_residueField_finrank_eq_one
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Module.finrank
        (padicCompletedUnramifiedCompleteDVF p).residueField
        (padicCompletedLevelCompleteDVF p n).residueField = 1 := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let E := padicCompletedLevelField p n
  let : IsScalarTower base.valuationSubring
      target.valuationSubring E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : target.maximalIdeal.LiesOver base.maximalIdeal :=
    maximalIdeal_liesOver base target
  have hfinrank :
      residueDegree base.toDVF target.toDVF =
        Module.finrank base.residueField target.residueField := by
    rw [residueDegree_eq_finrank_quotient base target]
    rfl
  change Module.finrank base.residueField target.residueField = 1
  calc
    Module.finrank base.residueField target.residueField =
        residueDegree base.toDVF target.toDVF :=
      hfinrank.symm
    _ = 1 := by
      simpa only [base, target] using
        padicCompletedLevel_residueDegree_eq_one p n

theorem padicCompletedLevel_residueMap_surjective
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Surjective
      (residueMap
        (padicCompletedUnramifiedCompleteDVF p).toDVF
        (padicCompletedLevelCompleteDVF p n).toDVF) := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  have hbijective :
      Function.Bijective
        (algebraMap base.residueField target.residueField) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap).1
      (by
        simpa only [base, target] using
          padicCompletedLevel_residueField_finrank_eq_one p n)
  exact hbijective.2

noncomputable def padicCompletedLevelResidueFieldEquiv
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedUnramifiedCompleteDVF p).residueField ≃+*
      (padicCompletedLevelCompleteDVF p n).residueField :=
  residueFieldEquivOfSurjective
    (padicCompletedUnramifiedCompleteDVF p).toDVF
    (padicCompletedLevelCompleteDVF p n).toDVF
    (padicCompletedLevel_residueMap_surjective p n)

@[simp]
theorem padicCompletedLevelResidueFieldEquiv_apply
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedUnramifiedCompleteDVF p).residueField) :
    padicCompletedLevelResidueFieldEquiv p n x =
      residueMap
        (padicCompletedUnramifiedCompleteDVF p).toDVF
        (padicCompletedLevelCompleteDVF p n).toDVF x :=
  rfl

@[simp]
theorem padicCompletedLevelResidueFieldEquiv_apply_residue
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
    padicCompletedLevelResidueFieldEquiv p n
        ((padicCompletedUnramifiedCompleteDVF p).residueMap a) =
      (padicCompletedLevelCompleteDVF p n).residueMap
        (integerMap
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF a) := by
  exact
    residueFieldEquivOfSurjective_apply_residue
      (padicCompletedUnramifiedCompleteDVF p).toDVF
      (padicCompletedLevelCompleteDVF p n).toDVF
      (padicCompletedLevel_residueMap_surjective p n) a

private theorem
    padicCompletedUnramifiedWitt_residue_frobenius_eq_pow
    (p : ℕ) [Fact p.Prime]
    (a : padicCompletedUnramifiedWittRing p) :
    IsLocalRing.residue (padicCompletedUnramifiedWittRing p)
        (WittVector.frobenius a) =
      IsLocalRing.residue (padicCompletedUnramifiedWittRing p) a ^ p := by
  calc
    IsLocalRing.residue (padicCompletedUnramifiedWittRing p)
        (WittVector.frobenius a) =
        IsLocalRing.residue (padicCompletedUnramifiedWittRing p)
          (a ^ p) := by
      rw [residue_eq_residue_iff_sub_mem_maximalIdeal,
        padicCompletedUnramifiedWittRing_maximalIdeal,
        ← WittVector.ker_constantCoeff]
      change
        WittVector.constantCoeff
          (WittVector.frobenius a - a ^ p) = 0
      rw [map_sub, map_pow, WittVector.constantCoeff_apply,
        WittVector.coeff_frobenius_charP]
      exact sub_self _
    _ =
        IsLocalRing.residue (padicCompletedUnramifiedWittRing p) a ^ p := by
      rw [map_pow]

theorem
    padicCompletedUnitFrobeniusIntegerEquiv_residue_apply_eq_pow
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicLocalField
      p).valuationSubringˣ)
    (x : (padicCompletedLevelCompleteDVF p n).residueField) :
    IsLocalRing.ResidueField.mapEquiv
        (padicCompletedUnitFrobeniusIntegerEquiv p n u) x =
      x ^ p := by
  let W := padicCompletedUnramifiedWittRing p
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let wittIntegerEquiv : W ≃+* base.valuationSubring :=
    padicCompletedUnramifiedWittRingEquivValuationSubring p
  let coefficientResidueEquiv :
      IsLocalRing.ResidueField W ≃+* target.residueField :=
    (IsLocalRing.ResidueField.mapEquiv wittIntegerEquiv).trans
      (padicCompletedLevelResidueFieldEquiv p n)
  have hcoefficient (a : W) :
      coefficientResidueEquiv (IsLocalRing.residue W a) =
        target.residueMap
          (padicCompletedLevelWittCoefficientHom p n a) := by
    simp only [coefficientResidueEquiv, RingEquiv.trans_apply,
      IsLocalRing.ResidueField.mapEquiv_apply]
    rfl
  obtain ⟨z, rfl⟩ := coefficientResidueEquiv.surjective x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  calc
    IsLocalRing.ResidueField.mapEquiv
        (padicCompletedUnitFrobeniusIntegerEquiv p n u)
        (coefficientResidueEquiv (IsLocalRing.residue W a)) =
        target.residueMap
          (padicCompletedUnitFrobeniusIntegerEquiv p n u
            (padicCompletedLevelWittCoefficientHom p n a)) := by
      rw [hcoefficient]
      rfl
    _ =
        target.residueMap
          (padicCompletedLevelWittCoefficientHom p n
            (WittVector.frobenius a)) := by
      rw [padicCompletedUnitFrobeniusIntegerEquiv_wittCoefficientHom]
    _ =
        coefficientResidueEquiv
          (IsLocalRing.residue W (WittVector.frobenius a)) :=
      (hcoefficient (WittVector.frobenius a)).symm
    _ =
        coefficientResidueEquiv
          (IsLocalRing.residue W a ^ p) := by
      rw [padicCompletedUnramifiedWitt_residue_frobenius_eq_pow]
    _ = coefficientResidueEquiv (IsLocalRing.residue W a) ^ p := by
      rw [map_pow]

end LubinTate
end
end


-- Catalan.Density.UnramifiedSup
section
open NumberField
noncomputable section
namespace Catalan.A3

lemma unramifiedAbelianQ_sup (p q : ℕ)
    (A B : IntermediateField (F p) Omega)
    (hA : UnramifiedAbelianQ p q A) (hB : UnramifiedAbelianQ p q B) :
    UnramifiedAbelianQ p q (A ⊔ B) := by
  let instFiniteA : FiniteDimensional (F p) A := hA.1
  let instFiniteB : FiniteDimensional (F p) B := hB.1
  let instNumberFieldA : NumberField A := NumberField.of_module_finite (F p) A
  let instNumberFieldB : NumberField B := NumberField.of_module_finite (F p) B
  let instNumberFieldSup : NumberField (A ⊔ B : IntermediateField (F p) Omega) :=
    NumberField.of_module_finite (F p) (A ⊔ B : IntermediateField (F p) Omega)
  let instGaloisA : IsGalois (F p) A := hA.2.1
  let instGaloisB : IsGalois (F p) B := hB.2.1
  let instGaloisSup : IsGalois (F p) (A ⊔ B : IntermediateField (F p) Omega) := {}
  let instAlgebraA : Algebra A (A ⊔ B : IntermediateField (F p) Omega) :=
    (IntermediateField.inclusion (show A ≤ A ⊔ B from le_sup_left)).toRingHom.toAlgebra
  let instAlgebraB : Algebra B (A ⊔ B : IntermediateField (F p) Omega) :=
    (IntermediateField.inclusion (show B ≤ A ⊔ B from le_sup_right)).toRingHom.toAlgebra
  let instTowerA : IsScalarTower (F p) A (A ⊔ B : IntermediateField (F p) Omega) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let instTowerB : IsScalarTower (F p) B (A ⊔ B : IntermediateField (F p) Omega) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hgen : ∀ σ : (A ⊔ B : IntermediateField (F p) Omega) ≃ₐ[F p] (A ⊔ B : IntermediateField (F p) Omega),
      σ.restrictNormal A = 1 → σ.restrictNormal B = 1 → σ = 1 := by
    intro σ hσA hσB
    have hhom := Catalan.FieldTower.sup_algHom_ext (F p) Omega
      (A ⊔ B : IntermediateField (F p) Omega) A B σ.toAlgHom
      (1 : (A ⊔ B : IntermediateField (F p) Omega) ≃ₐ[F p] (A ⊔ B : IntermediateField (F p) Omega)).toAlgHom
      (fun x => ?_) (fun x => ?_)
    · exact AlgEquiv.ext fun x => congrArg (fun f => f x) hhom
    · change σ (algebraMap A (A ⊔ B : IntermediateField (F p) Omega) x) = algebraMap A (A ⊔ B : IntermediateField (F p) Omega) x
      simpa only [hσA, AlgEquiv.one_apply] using
        (σ.restrictNormal_commutes A x).symm
    · change σ (algebraMap B (A ⊔ B : IntermediateField (F p) Omega) x) = algebraMap B (A ⊔ B : IntermediateField (F p) Omega) x
      simpa only [hσB, AlgEquiv.one_apply] using
        (σ.restrictNormal_commutes B x).symm
  refine ⟨inferInstance, instGaloisSup, ?_, ?_, ?_⟩
  · intro σ τ
    apply mul_inv_eq_one.mp
    apply hgen
    · change (AlgEquiv.restrictNormalHom A) ((σ * τ) * (τ * σ)⁻¹) = 1
      rw [map_mul, map_inv, map_mul, map_mul]
      exact mul_inv_eq_one.mpr (hA.2.2.1 _ _)
    · change (AlgEquiv.restrictNormalHom B) ((σ * τ) * (τ * σ)⁻¹) = 1
      rw [map_mul, map_inv, map_mul, map_mul]
      exact mul_inv_eq_one.mpr (hB.2.2.1 _ _)
  · intro σ
    apply hgen
    · change (AlgEquiv.restrictNormalHom A) (σ ^ q) = 1
      rw [map_pow]
      exact hA.2.2.2.1 _
    · change (AlgEquiv.restrictNormalHom B) (σ ^ q) = 1
      rw [map_pow]
      exact hB.2.2.2.1 _
  · intro P hP hPbot
    let instMaximalP : P.IsMaximal := hP
    apply inertiaTrivial_of_restrictions (F p) A B (A ⊔ B : IntermediateField (F p) Omega) hgen P
    · exact hA.2.2.2.2 (P.under (𝓞 A)) inferInstance (Ideal.under_ne_bot (𝓞 A) hPbot)
    · exact hB.2.2.2.2 (P.under (𝓞 B)) inferInstance (Ideal.under_ne_bot (𝓞 B) hPbot)

end Catalan.A3
end
end

