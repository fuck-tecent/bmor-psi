import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book030AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book032Valuation

-- ValuedFieldTheory.LocalField.Unramified.Definitions
section
noncomputable section

universe u v w x

open ValuationTheory.DiscreteValuationField

namespace ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L] [FiniteDimensional K L]

def IsFiniteUnramified (base : DVF.{u, v} K) (target : DVF.{w, x} L)
    [base.valuation.HasExtension target.valuation] : Prop :=
  Algebra.IsSeparable base.residueField target.residueField ∧
    degree base target = residueDegree base target

end ValuationTheory.DiscreteValuationField.ValuedExtension

namespace ValuationTheory.DiscreteValuationField.ValuedExtension

section AlgebraicUnramified

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable (base : CompleteDVF.{u, v} K) (ambient : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension ambient.valuation]

def IsFiniteUnramifiedSubextension (E : IntermediateField K L) : Prop :=
  ∃ hfin : FiniteDimensional K E,
    ∃ hsep : Algebra.IsSeparable K E,
      ∃ target : CompleteDVF.{w, x} E,
        ∃ hBase : base.valuation.HasExtension target.valuation,
          ∃ hAmbient : target.valuation.HasExtension ambient.valuation,
            letI : FiniteDimensional K E := hfin
            letI : Algebra.IsSeparable K E := hsep
            letI : base.valuation.HasExtension target.valuation := hBase
            letI : target.valuation.HasExtension ambient.valuation := hAmbient
            IsFiniteUnramified base.toDVF target.toDVF

def IsAlgebraicUnramifiedExtension : Prop :=
  ∀ S : Finset L, ∃ E : IntermediateField K L,
    (∀ x ∈ S, (x : L) ∈ E) ∧ IsFiniteUnramifiedSubextension base ambient E

omit [base.valuation.HasExtension ambient.valuation] in
theorem exists_isFiniteUnramifiedSubextension_of_fg
    (h : IsAlgebraicUnramifiedExtension base ambient)
    {E : IntermediateField K L} (hE : E.FG) :
    ∃ U : IntermediateField K L,
      E ≤ U ∧ IsFiniteUnramifiedSubextension base ambient U := by
  obtain ⟨S, hS⟩ := hE
  obtain ⟨U, hUS, hU⟩ := h S
  refine ⟨U, ?_, hU⟩
  rw [← hS]
  exact IntermediateField.adjoin_le_iff.2 fun x hx =>
    hUS x (by simpa using hx)

end AlgebraicUnramified

end ValuationTheory.DiscreteValuationField.ValuedExtension

namespace AlgebraicNumberTheory
namespace Valuations

section UnramifiedExtensions

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]

def exponentialValuationRestrict
    (w : LubinTate.Valuations.ExponentialValuation L) (E : IntermediateField K L) :
    LubinTate.Valuations.ExponentialValuation E where
  toFun x := w (x : L)
  eq_top_iff x := by
    rw [w.eq_top_iff]
    simp
  map_mul x y := by
    exact w.map_mul (x : L) (y : L)
  map_add_min x y := by
    exact w.map_add_min (x : L) (y : L)

@[simp]
theorem exponentialValuationRestrict_apply
    (w : LubinTate.Valuations.ExponentialValuation L) (E : IntermediateField K L) (x : E) :
    exponentialValuationRestrict w E x = w (x : L) :=
  rfl

theorem exponentialValuationRestrict_extends
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (E : IntermediateField K L) (a : K) :
    exponentialValuationRestrict w E (algebraMap K E a) = v a := by
  change w (algebraMap K L a) = v a
  exact hExt a

def unramifiedValuationRingValuationRingMap
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    LubinTate.Valuations.exponentialValuationSubring v →+*
      LubinTate.Valuations.exponentialValuationSubring w :=
  (algebraMap K L).restrict _ _ fun a ha ↦ by
    change (0 : WithTop ℝ) ≤ w (algebraMap K L a)
    rw [hExt]
    exact ha

@[simp]
theorem unramifiedValuationRingValuationRingMap_apply
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (a : LubinTate.Valuations.exponentialValuationSubring v) :
    ((unramifiedValuationRingValuationRingMap v w hExt a :
      LubinTate.Valuations.exponentialValuationSubring w) : L) =
        algebraMap K L (a : K) :=
  rfl

theorem unramifiedValuationRingValuationRingMap_isLocalHom
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    IsLocalHom (unramifiedValuationRingValuationRingMap v w hExt) := by
  constructor
  intro a ha
  have hwzero :
      w (((unramifiedValuationRingValuationRingMap v w hExt) a :
        LubinTate.Valuations.exponentialValuationSubring w) : L) = 0 :=
    LubinTate.Valuations.exponentialValuation_eq_zero_of_isUnit w ha
  have hvzero : v (a : K) = 0 := by
    rw [unramifiedValuationRingValuationRingMap_apply, hExt] at hwzero
    exact hwzero
  exact LubinTate.Valuations.isUnit_of_exponentialValuation_eq_zero v hvzero

def ResidueExtensionIsSeparable
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) : Prop :=
  let V := LubinTate.Valuations.exponentialValuationSubring v
  let W := LubinTate.Valuations.exponentialValuationSubring w
  let i := unramifiedValuationRingValuationRingMap v w hExt
  letI : IsLocalHom i :=
    unramifiedValuationRingValuationRingMap_isLocalHom v w hExt
  letI : Algebra V W := i.toAlgebra
  letI : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (IsLocalRing.ResidueField.map i).toAlgebra
  Algebra.IsSeparable (IsLocalRing.ResidueField V)
    (IsLocalRing.ResidueField W)

def FiniteUnramifiedExtension
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) : Prop :=
  ResidueExtensionIsSeparable v w hExt ∧
    Module.finrank K L = exponentialResidueDegree v w hExt

theorem finiteUnramifiedExtension_residue_isSeparable
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (h : FiniteUnramifiedExtension v w hExt) :
    ResidueExtensionIsSeparable v w hExt :=
  h.1

theorem finiteUnramifiedExtension_degree_eq_residueDegree
    [FiniteDimensional K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (h : FiniteUnramifiedExtension v w hExt) :
    Module.finrank K L = exponentialResidueDegree v w hExt := by
  exact h.2

def FiniteUnramifiedSubextension
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (E : IntermediateField K L) : Prop :=
  ∃ hfin : FiniteDimensional K E,
    letI : FiniteDimensional K E := hfin
    FiniteUnramifiedExtension v
      (exponentialValuationRestrict w E)
      (exponentialValuationRestrict_extends v w hExt E)

theorem finiteDimensional_of_finiteUnramifiedSubextension
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    {E : IntermediateField K L}
    (h : FiniteUnramifiedSubextension v w hExt E) :
    FiniteDimensional K E := by
  rcases h with ⟨hfin, _⟩
  exact hfin

def finiteUnramifiedSubextensionUnion
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) : Set L :=
  {x | ∃ E : IntermediateField K L,
    x ∈ E ∧ FiniteUnramifiedSubextension v w hExt E}

def AlgebraicUnramifiedExtension
    [Algebra.IsAlgebraic K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) : Prop :=
  finiteUnramifiedSubextensionUnion v w hExt = Set.univ

theorem algebraicUnramifiedExtension_iff
    [Algebra.IsAlgebraic K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) :
    AlgebraicUnramifiedExtension v w hExt ↔
      ∀ x : L, ∃ E : IntermediateField K L,
        x ∈ E ∧ FiniteUnramifiedSubextension v w hExt E := by
  rw [AlgebraicUnramifiedExtension, Set.eq_univ_iff_forall]
  rfl

def AlgebraicUnramifiedExtensionFiniteSupport
    [Algebra.IsAlgebraic K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a) : Prop :=
  ∀ S : Finset L, ∃ E : IntermediateField K L,
    (∀ x ∈ S, x ∈ E) ∧ FiniteUnramifiedSubextension v w hExt E

theorem algebraicUnramifiedExtension_of_finiteSupport
    [Algebra.IsAlgebraic K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (h : AlgebraicUnramifiedExtensionFiniteSupport v w hExt) :
    AlgebraicUnramifiedExtension v w hExt := by
  rw [algebraicUnramifiedExtension_iff]
  intro x
  obtain ⟨E, hmem, hE⟩ := h {x}
  exact ⟨E, hmem x (by simp), hE⟩

end UnramifiedExtensions

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.LocalField.Unramified.HenselianAlgebraicExtension
section
noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

universe u

theorem exponentialValuation_hasUniqueAlgebraicValuationSubringExtensions
    {K : Type u} [Field K]
    (v : LubinTate.Valuations.ExponentialValuation K)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    HasUniqueAlgebraicValuationSubringExtensions
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v) := by
  let av := exponentialAssociatedAbsoluteValue v
  have hav : LubinTate.Valuations.AssociatedAbsoluteValue v (Real.exp 1) av :=
    exponentialAssociatedAbsoluteValue_associated v
  have havNonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue av :=
    associatedAbsoluteValue_nonarchimedean v (Real.exp 1) av hav
  let Vv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v
  let Va := absoluteValueValuationSubring av havNonarch
  have hV : Vv = Va :=
    associatedAbsoluteValue_valuationSubring_eq
      v (Real.exp 1) av havNonarch hav
  have hhensA : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization Va.valuation := by
    rw [← hV]
    exact hhens
  change HasUniqueAlgebraicValuationSubringExtensions Vv
  rw [hV]
  exact henselianUniqueExtension_unique_algebraic_valuationSubring_extensions_of_henselian
    av havNonarch hhensA

theorem henselianValuation_of_algebraic_extension
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : LubinTate.Valuations.ExponentialValuation K) (w : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, w (algebraMap K L a) = v a)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v).valuation) :
    ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (LubinTate.Valuations.exponentialValuationSubringAsValuationSubring w).valuation := by
  let av := exponentialAssociatedAbsoluteValue v
  let aw := exponentialAssociatedAbsoluteValue w
  have hav : LubinTate.Valuations.AssociatedAbsoluteValue v (Real.exp 1) av :=
    exponentialAssociatedAbsoluteValue_associated v
  have haw : LubinTate.Valuations.AssociatedAbsoluteValue w (Real.exp 1) aw :=
    exponentialAssociatedAbsoluteValue_associated w
  have havNonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue av :=
    associatedAbsoluteValue_nonarchimedean v (Real.exp 1) av hav
  have hawNonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue aw :=
    associatedAbsoluteValue_nonarchimedean w (Real.exp 1) aw haw
  let Vv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring v
  let Wv := LubinTate.Valuations.exponentialValuationSubringAsValuationSubring w
  let Va := absoluteValueValuationSubring av havNonarch
  let Wa := absoluteValueValuationSubring aw hawNonarch
  have hV : Vv = Va :=
    associatedAbsoluteValue_valuationSubring_eq
      v (Real.exp 1) av havNonarch hav
  have hW : Wv = Wa :=
    associatedAbsoluteValue_valuationSubring_eq
      w (Real.exp 1) aw hawNonarch haw
  have habsExt : ∀ a : K, aw (algebraMap K L a) = av a :=
    associatedAbsoluteValue_extends
      v w hExt (Real.exp 1) av aw hav haw
  have hVaWa : Va.valuation.HasExtension Wa.valuation :=
    absoluteValueValuation_hasExtension_of_extends
      av aw havNonarch hawNonarch habsExt
  have hVvWv : Vv.valuation.HasExtension Wv.valuation := by
    rw [hV, hW]
    exact hVaWa
  let : Vv.valuation.HasExtension Wv.valuation := hVvWv
  have hUniqueV : HasUniqueAlgebraicValuationSubringExtensions Vv :=
    exponentialValuation_hasUniqueAlgebraicValuationSubringExtensions
      v hhens
  have hUniqueVW : HasUniqueValuationSubringExtension (L := L) Vv :=
    hUniqueV L
  have hUniqueW : HasUniqueAlgebraicValuationSubringExtensions Wv := by
    intro M _fieldM _algLM _algM
    let : Algebra K M :=
      ((algebraMap L M).comp (algebraMap K L)).toAlgebra
    let : IsScalarTower K L M :=
      IsScalarTower.of_algebraMap_eq (by intro; rfl)
    let : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.trans K L M
    obtain ⟨B, hVB, hBunique⟩ := hUniqueV M
    let : Vv.valuation.HasExtension B.valuation := hVB
    let vBL := B.valuation.comap (algebraMap L M)
    have hVvBL : Vv.valuation.HasExtension vBL :=
      DiscreteValuationField.Valuation.comap_to_middle_hasExtension_of_top_hasExtension
        Vv.valuation B.valuation
    let : Vv.valuation.HasExtension vBL := hVvBL
    have hVvRestrict :
        Vv.valuation.HasExtension vBL.valuationSubring.valuation := by
      apply Valuation.HasExtension.ofComapInteger
      ext a
      simp only [Subring.mem_comap, Valuation.mem_integer_iff,
        ValuationSubring.valuation_le_one_iff]
      rw [vBL.mem_valuationSubring_iff]
      rw [← Vv.valuationSubring_valuation]
      rw [Vv.valuation.mem_valuationSubring_iff]
      exact Valuation.HasExtension.val_map_le_one_iff
        (vR := Vv.valuation) (vA := vBL) a
    let : Vv.valuation.HasExtension vBL.valuationSubring.valuation :=
      hVvRestrict
    have hrestrict : vBL.valuationSubring = Wv := by
      obtain ⟨W0, hVW0, hW0unique⟩ := hUniqueVW
      exact (hW0unique vBL.valuationSubring inferInstance).trans
        (hW0unique Wv inferInstance).symm
    have hWB : Wv.valuation.HasExtension B.valuation := by
      apply Valuation.HasExtension.ofComapInteger
      change vBL.valuationSubring.toSubring =
        Wv.valuation.valuationSubring.toSubring
      rw [ValuationSubring.valuationSubring_valuation]
      exact congrArg ValuationSubring.toSubring hrestrict
    refine ⟨B, hWB, ?_⟩
    intro C hWC
    let : Wv.valuation.HasExtension C.valuation := hWC
    let : Vv.valuation.HasExtension C.valuation :=
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_trans
        Vv.valuation Wv.valuation C.valuation
    exact hBunique C inferInstance
  change ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
    Wv.valuation.valuationSubring
  rw [ValuationSubring.valuationSubring_valuation]
  exact henselFactorization_of_unique_algebraic_valuationSubring_extensions
    Wv hUniqueW

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.AbsoluteValue.ExponentialValuation
section
noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

variable {K : Type*} [Field K]

def absoluteValueExponentialValuation
    (abv : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue abv) :
    LubinTate.Valuations.ExponentialValuation K := by
  classical
  refine
    { toFun := fun x ↦
        if x = 0 then ⊤ else ((-Real.log (abv x) : ℝ) : WithTop ℝ)
      eq_top_iff := ?_
      map_mul := ?_
      map_add_min := ?_ }
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  · intro x y
    by_cases hx : x = 0
    · subst x
      simp
    by_cases hy : y = 0
    · subst y
      simp
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [hx, hy, hxy, ite_false, map_mul]
    rw [Real.log_mul (abv.ne_zero hx) (abv.ne_zero hy)]
    simp only [neg_add, WithTop.coe_add]
  · intro x y
    by_cases hx : x = 0
    · subst x
      simp
    by_cases hy : y = 0
    · subst y
      simp
    by_cases hxy : x + y = 0
    · simp [hxy]
    simp only [hx, hy, hxy, ite_false]
    apply WithTop.coe_le_coe.mpr
    by_cases hle : abv x ≤ abv y
    · have hlogxy : Real.log (abv x) ≤ Real.log (abv y) :=
        Real.strictMonoOn_log.monotoneOn (abv.pos hx) (abv.pos hy) hle
      rw [min_eq_right (neg_le_neg hlogxy)]
      apply neg_le_neg
      exact Real.strictMonoOn_log.monotoneOn (abv.pos hxy) (abv.pos hy)
        (((LubinTate.Valuations.strong_triangle_of_nonarchimedean abv hnonarch)
          x y).trans (max_eq_right hle).le)
    · have hyx : abv y ≤ abv x := le_of_not_ge hle
      have hlogyx : Real.log (abv y) ≤ Real.log (abv x) :=
        Real.strictMonoOn_log.monotoneOn (abv.pos hy) (abv.pos hx) hyx
      rw [min_eq_left (neg_le_neg hlogyx)]
      apply neg_le_neg
      exact Real.strictMonoOn_log.monotoneOn (abv.pos hxy) (abv.pos hx)
        (((LubinTate.Valuations.strong_triangle_of_nonarchimedean abv hnonarch)
          x y).trans (max_eq_left hyx).le)

@[simp] theorem absoluteValueExponentialValuation_apply_ne_zero
    (abv : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue abv)
    {x : K} (hx : x ≠ 0) :
    absoluteValueExponentialValuation abv hnonarch x =
      ((-Real.log (abv x) : ℝ) : WithTop ℝ) := by
  simp [absoluteValueExponentialValuation, hx]

theorem absoluteValueExponentialValuation_associated
    (abv : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue abv) :
    LubinTate.Valuations.AssociatedAbsoluteValue
      (absoluteValueExponentialValuation abv hnonarch)
      (Real.exp 1) abv := by
  refine ⟨Real.one_lt_exp_iff.mpr zero_lt_one, ?_⟩
  intro x hx
  refine ⟨-Real.log (abv x), ?_, ?_⟩
  · simp [absoluteValueExponentialValuation, hx]
  · simp only [neg_neg]
    exact (Real.exp_log (abv.pos hx)).symm.trans
      (Real.exp_one_rpow (Real.log (abv x))).symm

theorem exponentialValuation_ext
    (v w : LubinTate.Valuations.ExponentialValuation K) (h : ∀ x, v x = w x) : v = w := by
  cases v with
  | mk vf vtop vmul vadd =>
      cases w with
      | mk wf wtop wmul wadd =>
          have hvw : vf = wf := funext h
          subst wf
          rfl

theorem absoluteValueExponentialValuation_associated_eq
    (v : LubinTate.Valuations.ExponentialValuation K) :
    absoluteValueExponentialValuation
        (exponentialAssociatedAbsoluteValue v)
        (associatedAbsoluteValue_nonarchimedean v (Real.exp 1)
          (exponentialAssociatedAbsoluteValue v)
          (exponentialAssociatedAbsoluteValue_associated v)) = v := by
  apply exponentialValuation_ext
  intro x
  by_cases hx : x = 0
  · subst x
    simp [absoluteValueExponentialValuation,
      exponentialAssociatedAbsoluteValue, (v.eq_top_iff 0).mpr rfl]
  · rw [absoluteValueExponentialValuation_apply_ne_zero _ _ hx]
    simp [exponentialAssociatedAbsoluteValue, hx, Real.log_exp,
      WithTop.coe_untop₀_of_ne_top
        (LubinTate.Valuations.exponentialValuation_ne_top_of_ne_zero v hx)]

theorem absoluteValueExponentialValuation_extends
    {L : Type*} [Field L] [Algebra K L]
    (av : AbsoluteValue K ℝ) (aw : AbsoluteValue L ℝ)
    (hav : LubinTate.Valuations.NonarchimedeanAbsoluteValue av)
    (haw : LubinTate.Valuations.NonarchimedeanAbsoluteValue aw)
    (hExt : ∀ x : K, aw (algebraMap K L x) = av x) :
    ∀ x : K,
      absoluteValueExponentialValuation aw haw (algebraMap K L x) =
        absoluteValueExponentialValuation av hav x := by
  intro x
  by_cases hx : x = 0
  · subst x
    simp [absoluteValueExponentialValuation]
  · have hmx : algebraMap K L x ≠ 0 := (map_ne_zero _).mpr hx
    simp [absoluteValueExponentialValuation, hx, hmx, hExt]

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Ramification.GaloisValuation.AbsoluteGalois.FiniteLevelValuationRestriction
section
namespace RamificationTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.HenselianDVF

noncomputable section

universe u v w z

namespace ValuationSubring

variable {K : Type u} [Field K] (A : ValuationSubring K)

theorem mem_iff_pow_mem (x : K) {n : ℕ} (hn : 0 < n) :
    x ∈ A ↔ x ^ n ∈ A := by
  constructor
  · intro hx
    exact A.toSubring.pow_mem hx n
  · intro hxpow
    induction n with
    | zero =>
        cases hn
    | succ n ih =>
        by_cases hn0 : n = 0
        · simpa [hn0] using hxpow
        · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
          by_cases hx0 : x = 0
          · simp [hx0]
          rcases A.mem_or_inv_mem x with hx | hxinv
          · exact hx
          · have hxpred : x ^ n ∈ A := by
              have hmul : x ^ (n + 1) * x⁻¹ ∈ A :=
                A.mul_mem _ _ hxpow hxinv
              have hpow : x ^ (n + 1) * x⁻¹ = x ^ n := by
                rw [pow_succ, mul_assoc, mul_inv_cancel₀, mul_one]
                exact hx0
              simpa [hpow] using hmul
            exact ih hnpos hxpred

theorem mem_of_pow_mem (x : K) {n : ℕ} (hn : 0 < n) (hx : x ^ n ∈ A) :
    x ∈ A :=
  (mem_iff_pow_mem A x hn).2 hx

theorem pow_mem_iff_mem (x : K) {n : ℕ} (hn : 0 < n) :
    x ^ n ∈ A ↔ x ∈ A :=
  (mem_iff_pow_mem A x hn).symm

section RestrictIntermediateField

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]

def restrictIntermediateField
    (A : ValuationSubring Ω) (E : IntermediateField K Ω) :
    ValuationSubring E :=
  A.comap (algebraMap E Ω)

@[simp] theorem restrictIntermediateField_eq_comap
    (A : ValuationSubring Ω) (E : IntermediateField K Ω) :
    (restrictIntermediateField A E) = A.comap (algebraMap E Ω) :=
  rfl

@[simp] theorem mem_restrictIntermediateField_iff
    (A : ValuationSubring Ω) (E : IntermediateField K Ω) (x : E) :
    x ∈ (restrictIntermediateField A E) ↔ (x : Ω) ∈ A :=
  Iff.rfl

theorem restrictIntermediateField_hasExtension
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [Valuation.HasExtension v A.valuation]
    (E : IntermediateField K Ω) :
    Valuation.HasExtension v ((restrictIntermediateField A E)).valuation := by
  apply Valuation.HasExtension.ofComapInteger
  ext x
  simp only [Subring.mem_comap, Valuation.mem_integer_iff,
    ValuationSubring.valuation_le_one_iff,
    mem_restrictIntermediateField_iff]
  change algebraMap E Ω (algebraMap K E x) ∈ A ↔ v x ≤ 1
  rw [← IsScalarTower.algebraMap_apply K E Ω x]
  rw [← A.valuation_le_one_iff (algebraMap K Ω x)]
  exact Valuation.HasExtension.val_map_le_one_iff
    (vR := v) (vA := A.valuation) x

open scoped Pointwise

theorem mem_inv_smul_iff_apply_mem
    (A : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (z : Ω) :
    z ∈ σ⁻¹ • A ↔ σ z ∈ A := by
  simpa [AlgEquiv.smul_def] using
    (ValuationSubring.mem_inv_pointwise_smul_iff
      (g := σ) (S := A) (x := z))

theorem mem_smul_valuationSubring_iff
    (A : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (z : Ω) :
    z ∈ σ • A ↔ σ⁻¹ z ∈ A := by
  simpa [AlgEquiv.smul_def] using
    (ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem
      (g := σ) (S := A) (x := z))

theorem smul_hasExtension
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [Valuation.HasExtension v A.valuation]
    (σ : Ω ≃ₐ[K] Ω) :
    Valuation.HasExtension v (σ • A).valuation := by
  apply Valuation.HasExtension.ofComapInteger
  ext x
  simp [ValuationSubring.integer_valuation, Valuation.mem_integer_iff]
  rw [Subring.mem_pointwise_smul_iff_inv_smul_mem]
  have hcomm : (σ⁻¹) (algebraMap K Ω x) = algebraMap K Ω x :=
    (σ⁻¹).commutes x
  change (σ⁻¹) (algebraMap K Ω x) ∈ A.toSubring ↔ v x ≤ 1
  rw [hcomm]
  change (algebraMap K Ω x) ∈ A ↔ v x ≤ 1
  rw [← A.valuation_le_one_iff (algebraMap K Ω x)]
  exact Valuation.HasExtension.val_map_le_one_iff
    (vR := v) (vA := A.valuation) x

theorem restrictIntermediateField_smul_hasExtension
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [Valuation.HasExtension v A.valuation]
    (σ : Ω ≃ₐ[K] Ω) (E : IntermediateField K Ω) :
    Valuation.HasExtension v ((restrictIntermediateField (σ • A) E)).valuation := by
  have hσ : Valuation.HasExtension v (σ • A).valuation :=
    smul_hasExtension v A σ
  exact restrictIntermediateField_hasExtension
    (v := v) (A := σ • A) E

theorem restrictIntermediateField_inv_smul_hasExtension
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [Valuation.HasExtension v A.valuation]
    (σ : Ω ≃ₐ[K] Ω) (E : IntermediateField K Ω) :
    Valuation.HasExtension v ((restrictIntermediateField (σ⁻¹ • A) E)).valuation :=
  restrictIntermediateField_smul_hasExtension v A σ⁻¹ E

theorem restrictIntermediateField_eq_inv_smul_restrictIntermediateField_of_unique
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [Valuation.HasExtension v A.valuation]
    (E : IntermediateField K Ω)
    (huniq :
      ∀ (B : ValuationSubring E)
        [Valuation.HasExtension v B.valuation],
          (restrictIntermediateField A E) = B)
    (σ : Ω ≃ₐ[K] Ω) :
    (restrictIntermediateField A E) = (restrictIntermediateField (σ⁻¹ • A) E) := by
  have hC : Valuation.HasExtension v
      ((restrictIntermediateField (σ⁻¹ • A) E)).valuation :=
    restrictIntermediateField_inv_smul_hasExtension v A σ E
  exact huniq ((restrictIntermediateField (σ⁻¹ • A) E))

theorem mem_algEquiv_apply_iff_of_restrictIntermediateField_unique
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring Ω)
    [Valuation.HasExtension v A.valuation]
    (E : IntermediateField K Ω)
    (huniq :
      ∀ (B : ValuationSubring E)
        [Valuation.HasExtension v B.valuation],
          (restrictIntermediateField A E) = B)
    (σ : Ω ≃ₐ[K] Ω) (x : E) :
    ((x : Ω) ∈ A) ↔ σ (x : Ω) ∈ A := by
  let B : ValuationSubring E := (restrictIntermediateField A E)
  let C : ValuationSubring E := (restrictIntermediateField (σ⁻¹ • A) E)
  have hBC : B = C := by
    simpa [B, C] using
      restrictIntermediateField_eq_inv_smul_restrictIntermediateField_of_unique
        v A E huniq σ
  constructor
  · intro hx
    have hxB : x ∈ B := by
      simpa [B] using hx
    have hxC : x ∈ C := by
      simpa [hBC] using hxB
    have hxInv : (x : Ω) ∈ σ⁻¹ • A := by
      simpa [C] using hxC
    exact (mem_inv_smul_iff_apply_mem A σ (x : Ω)).1 hxInv
  · intro hxσ
    have hxInv : (x : Ω) ∈ σ⁻¹ • A := by
      exact (mem_inv_smul_iff_apply_mem A σ (x : Ω)).2 hxσ
    have hxC : x ∈ C := by
      simpa [C] using hxInv
    have hxB : x ∈ B := by
      simpa [hBC] using hxC
    simpa [B] using hxB

theorem mem_algEquiv_apply_iff_of_restrictIntermediateField_henselianUnique
    (base : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, w} K)
    (A : ValuationSubring Ω)
    [Valuation.HasExtension base.valuation A.valuation]
    (E : IntermediateField K Ω)
    (target : ValuationTheory.DiscreteValuationField.HenselianDVF.{v, z} E)
    (hA : target.valuation.valuationSubring = (restrictIntermediateField A E))
    (huniq :
      HasUniqueValuationExtension.{u, w, v, z, v}
        base target)
    (σ : Ω ≃ₐ[K] Ω) (x : E) :
    ((x : Ω) ∈ A) ↔ σ (x : Ω) ∈ A := by
  refine
    mem_algEquiv_apply_iff_of_restrictIntermediateField_unique
      base.valuation A E ?_ σ x
  intro B hB
  have htarget :
      target.valuation.valuationSubring = B := by
    have hsub :=
      valuationSubring_eq_of_hasUniqueValuationExtension
          base target huniq B.valuation
    simpa [ValuationSubring.valuationSubring_valuation] using hsub
  exact hA.symm.trans htarget

end RestrictIntermediateField

end ValuationSubring

theorem exists_finite_separable_intermediate_pow_mem
    {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (z : Ω) :
    ∃ n : ℕ, ∃ E : IntermediateField K Ω,
      0 < n ∧ FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧ z ^ n ∈ E := by
  let S : IntermediateField K Ω := separableClosure K Ω
  let q : ℕ := ringExpChar S
  have hq : 0 < q := by
    dsimp [q, ringExpChar]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)
  obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem S q z
  refine ⟨q ^ m, IntermediateField.adjoin K ({z ^ (q ^ m)} : Set Ω),
    pow_pos hq m, ?_, ?_, ?_⟩
  · exact IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := K) (z ^ (q ^ m)))
  · have hmem : z ^ (q ^ m) ∈ separableClosure K Ω := by
      have hmem' : algebraMap S Ω y ∈ separableClosure K Ω := by
        simp [S, y.2]
      simpa [hy] using hmem'
    exact (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
      (F := K) (E := Ω)).2 (mem_separableClosure_iff.1 hmem)
  · exact IntermediateField.mem_adjoin_simple_self K (z ^ (q ^ m))

theorem exists_pow_isSeparable_of_isAlgebraic
    {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (z : Ω) :
    ∃ n : ℕ, 0 < n ∧ IsSeparable K (z ^ n) := by
  obtain ⟨n, E, hn, _hFin, hSep, hzE⟩ :=
    RamificationTheory.exists_finite_separable_intermediate_pow_mem (K := K) z
  let : Algebra.IsSeparable K E := hSep
  exact ⟨n, hn, (mem_separableClosure_iff).1 ((le_separableClosure K Ω E) hzE)⟩

end

end RamificationTheory
end


-- ValuedFieldTheory.Ramification.GaloisValuation.AbsoluteGalois.AbsoluteRamification
section
namespace RamificationTheory

open ValuationTheory

noncomputable section

universe u v w z

namespace Field
namespace absoluteGaloisGroup

open scoped Topology Pointwise
open CategoryTheory

section AbsoluteRamification

variable (K : Type u) [Field K]

theorem apply_pow
    (σ : Field.absoluteGaloisGroup K) (z : AlgebraicClosure K) (n : ℕ) :
    (show Gal(AlgebraicClosure K / K) from σ) (z ^ n) =
      ((show Gal(AlgebraicClosure K / K) from σ) z) ^ n := by
  exact map_pow (show Gal(AlgebraicClosure K / K) from σ) z n

noncomputable instance absoluteGaloisGroupMulSemiringActionAlgebraicClosure :
    MulSemiringAction
      (Field.absoluteGaloisGroup K) (AlgebraicClosure K) := by
  change MulSemiringAction
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (AlgebraicClosure K)
  infer_instance

abbrev decompositionSubgroup
    (A : ValuationSubring (AlgebraicClosure K)) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  A.decompositionSubgroup K

instance decompositionSubgroupMulSemiringAction
    (A : ValuationSubring (AlgebraicClosure K)) :
    MulSemiringAction (decompositionSubgroup K A) A := by
  change MulSemiringAction (A.decompositionSubgroup K) A
  infer_instance

theorem decompositionSubgroup_eq_stabilizer
    (A : ValuationSubring (AlgebraicClosure K)) :
    decompositionSubgroup K A =
      MulAction.stabilizer (Field.absoluteGaloisGroup K) A :=
  rfl

@[simp] theorem mem_decompositionSubgroup_iff
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ decompositionSubgroup K A ↔ σ • A = A := by
  rw [decompositionSubgroup_eq_stabilizer, MulAction.mem_stabilizer_iff]

theorem decompositionSubgroup_eq_top_iff_forall_smul_eq
    (A : ValuationSubring (AlgebraicClosure K)) :
    decompositionSubgroup K A = ⊤ ↔
      ∀ σ : Field.absoluteGaloisGroup K, σ • A = A := by
  constructor
  · intro hA σ
    rw [← mem_decompositionSubgroup_iff (K := K) A σ]
    rw [hA]
    exact Subgroup.mem_top σ
  · intro hA
    ext σ
    rw [mem_decompositionSubgroup_iff]
    simp [hA σ]

theorem decompositionSubgroup_eq_top_of_finite_separable_restrictUnique
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension v A.valuation]
    (huniq :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∀ (B : ValuationSubring E)
            [Valuation.HasExtension v B.valuation],
              (RamificationTheory.ValuationSubring.restrictIntermediateField A E) = B) :
    decompositionSubgroup K A = ⊤ := by
  have hpres
      (σ : Field.absoluteGaloisGroup K) (z : AlgebraicClosure K) :
      z ∈ A ↔ (show Gal(AlgebraicClosure K / K) from σ) z ∈ A := by
    obtain ⟨n, E, hn, hFin, hSep, hzpowE⟩ :=
      RamificationTheory.exists_finite_separable_intermediate_pow_mem (K := K) z
    let : FiniteDimensional K E := hFin
    let : Algebra.IsSeparable K E := hSep
    let x : E := ⟨z ^ n, hzpowE⟩
    have hlevel :
        ((x : AlgebraicClosure K) ∈ A) ↔
          (show Gal(AlgebraicClosure K / K) from σ)
            (x : AlgebraicClosure K) ∈ A := by
      exact
        RamificationTheory.ValuationSubring.mem_algEquiv_apply_iff_of_restrictIntermediateField_unique
          (v := v) (A := A) (E := E) (huniq E)
          (show Gal(AlgebraicClosure K / K) from σ) x
    have hpow :
        z ^ n ∈ A ↔
          (show Gal(AlgebraicClosure K / K) from σ) (z ^ n) ∈ A := by
      simpa [x] using hlevel
    have hpowmap :
        z ^ n ∈ A ↔
          ((show Gal(AlgebraicClosure K / K) from σ) z) ^ n ∈ A := by
      simpa [apply_pow (K := K) σ z n] using hpow
    exact (RamificationTheory.ValuationSubring.mem_iff_pow_mem A z hn).trans
      (hpowmap.trans
        (RamificationTheory.ValuationSubring.mem_iff_pow_mem A
          ((show Gal(AlgebraicClosure K / K) from σ) z) hn).symm)
  rw [decompositionSubgroup_eq_top_iff_forall_smul_eq]
  intro σ
  ext z
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change (show Gal(AlgebraicClosure K / K) from σ⁻¹) z ∈ A ↔ z ∈ A
  exact (hpres σ⁻¹ z).symm

theorem valuationSubring_mem_preserved_on_finite_separable_intermediate_of_restrictUnique
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (huniq :
      ∀ (B : ValuationSubring E)
        [Valuation.HasExtension F.valuation B.valuation],
          (RamificationTheory.ValuationSubring.restrictIntermediateField A E) = B)
    (σ : Field.absoluteGaloisGroup K) (x : E) :
    ((x : AlgebraicClosure K) ∈ A) ↔
      (show Gal(AlgebraicClosure K / K) from σ) (x : AlgebraicClosure K) ∈ A :=
  RamificationTheory.ValuationSubring.mem_algEquiv_apply_iff_of_restrictIntermediateField_unique
    (v := F.valuation) (A := A) (E := E) huniq
    (show Gal(AlgebraicClosure K / K) from σ) x

theorem valuationSubring_mem_preserved_on_finite_separable_intermediate_of_integral
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (hintegral :
      ∀ (B : ValuationSubring E)
        [Valuation.HasExtension F.valuation B.valuation],
          Algebra.IsIntegral F.valuation.valuationSubring
            B.valuation.valuationSubring)
    (σ : Field.absoluteGaloisGroup K) (x : E) :
    ((x : AlgebraicClosure K) ∈ A) ↔
      (show Gal(AlgebraicClosure K / K) from σ) (x : AlgebraicClosure K) ∈ A := by
  exact
    valuationSubring_mem_preserved_on_finite_separable_intermediate_of_restrictUnique
      (K := K) (F := F) (A := A) (E := E)
      (huniq := by
        intro B _
        have hAExt : Valuation.HasExtension F.valuation
            ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation :=
          RamificationTheory.ValuationSubring.restrictIntermediateField_hasExtension
            (v := F.valuation) (A := A) E
        have hAInt : Algebra.IsIntegral F.valuation.valuationSubring
            ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation.valuationSubring :=
          hintegral ((RamificationTheory.ValuationSubring.restrictIntermediateField A E))
        have hBInt : Algebra.IsIntegral F.valuation.valuationSubring
            B.valuation.valuationSubring :=
          hintegral B
        have hsub :
            ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation.valuationSubring =
              B.valuation.valuationSubring := by
          ext z
          constructor
          · intro hz
            have hz_int : z ∈ integralClosure F.valuation.valuationSubring E :=
              ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_mem_integralClosure_of_isIntegral
                (L := E) F.valuation ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation ⟨z, hz⟩
            exact
              ValuationTheory.DiscreteValuationField.Valuation.integralClosure_mem_valuationSubring_of_hasExtension
                (L := E) F.valuation B.valuation ⟨z, hz_int⟩
          · intro hz
            have hz_int : z ∈ integralClosure F.valuation.valuationSubring E :=
              ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_mem_integralClosure_of_isIntegral
                (L := E) F.valuation B.valuation ⟨z, hz⟩
            exact
              ValuationTheory.DiscreteValuationField.Valuation.integralClosure_mem_valuationSubring_of_hasExtension
                (L := E) F.valuation ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation ⟨z, hz_int⟩
        calc
          RamificationTheory.ValuationSubring.restrictIntermediateField A E =
              (RamificationTheory.ValuationSubring.restrictIntermediateField A E).valuation.valuationSubring :=
            (ValuationSubring.valuationSubring_valuation _).symm
          _ = B.valuation.valuationSubring := hsub
          _ = B := ValuationSubring.valuationSubring_valuation B)
      (σ := σ) (x := x)

theorem valuationSubring_mem_preserved_on_finite_separable_intermediate_of_moduleFinite
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (hfinite :
      ∀ (B : ValuationSubring E)
        [Valuation.HasExtension F.valuation B.valuation],
          Module.Finite F.valuation.valuationSubring
            B.valuation.valuationSubring)
    (σ : Field.absoluteGaloisGroup K) (x : E) :
    ((x : AlgebraicClosure K) ∈ A) ↔
      (show Gal(AlgebraicClosure K / K) from σ) (x : AlgebraicClosure K) ∈ A :=
  valuationSubring_mem_preserved_on_finite_separable_intermediate_of_integral
    (K := K) (F := F) (A := A) (E := E)
    (hintegral := by
      intro B _
      let : Module.Finite F.valuation.valuationSubring
          B.valuation.valuationSubring :=
        hfinite B
      infer_instance)
    (σ := σ) (x := x)

theorem valuationSubring_mem_preserved_on_finite_separable_intermediate
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (target : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, w} E)
    (hA : target.valuation.valuationSubring = (RamificationTheory.ValuationSubring.restrictIntermediateField A E))
    (huniq :
      ValuationTheory.DiscreteValuationField.HenselianDVF.HasUniqueValuationExtension.{u, v, u, w, u}
        F target)
    (σ : Field.absoluteGaloisGroup K) (x : E) :
    ((x : AlgebraicClosure K) ∈ A) ↔
      (show Gal(AlgebraicClosure K / K) from σ) (x : AlgebraicClosure K) ∈ A :=
  RamificationTheory.ValuationSubring.mem_algEquiv_apply_iff_of_restrictIntermediateField_henselianUnique
    (base := F) (A := A) (E := E) (target := target) hA huniq
    (show Gal(AlgebraicClosure K / K) from σ) x

theorem decompositionSubgroup_eq_top_of_henselianDVF_restrictUnique
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (huniq :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∀ (B : ValuationSubring E)
            [Valuation.HasExtension F.valuation B.valuation],
              (RamificationTheory.ValuationSubring.restrictIntermediateField A E) = B) :
    decompositionSubgroup K A = ⊤ :=
  decompositionSubgroup_eq_top_of_finite_separable_restrictUnique
    (K := K) (v := F.valuation) (A := A) (huniq := huniq)

theorem decompositionSubgroup_eq_top_of_finite_separable_integral
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (hintegral :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∀ (B : ValuationSubring E)
            [Valuation.HasExtension F.valuation B.valuation],
              Algebra.IsIntegral F.valuation.valuationSubring
                B.valuation.valuationSubring) :
    decompositionSubgroup K A = ⊤ := by
  apply decompositionSubgroup_eq_top_of_henselianDVF_restrictUnique
    (F := F) (A := A)
  intro E _ _ B _
  have hAExt : Valuation.HasExtension F.valuation
      ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation :=
    RamificationTheory.ValuationSubring.restrictIntermediateField_hasExtension
      (v := F.valuation) (A := A) E
  have hAInt : Algebra.IsIntegral F.valuation.valuationSubring
      ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation.valuationSubring :=
    hintegral E ((RamificationTheory.ValuationSubring.restrictIntermediateField A E))
  have hBInt : Algebra.IsIntegral F.valuation.valuationSubring
      B.valuation.valuationSubring :=
    hintegral E B
  have hsub :
      ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation.valuationSubring =
        B.valuation.valuationSubring := by
    ext z
    constructor
    · intro hz
      have hz_int : z ∈ integralClosure F.valuation.valuationSubring E :=
        ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_mem_integralClosure_of_isIntegral
          (L := E) F.valuation ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation ⟨z, hz⟩
      exact
        ValuationTheory.DiscreteValuationField.Valuation.integralClosure_mem_valuationSubring_of_hasExtension
          (L := E) F.valuation B.valuation ⟨z, hz_int⟩
    · intro hz
      have hz_int : z ∈ integralClosure F.valuation.valuationSubring E :=
        ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_mem_integralClosure_of_isIntegral
          (L := E) F.valuation B.valuation ⟨z, hz⟩
      exact
        ValuationTheory.DiscreteValuationField.Valuation.integralClosure_mem_valuationSubring_of_hasExtension
          (L := E) F.valuation ((RamificationTheory.ValuationSubring.restrictIntermediateField A E)).valuation ⟨z, hz_int⟩
  calc
    RamificationTheory.ValuationSubring.restrictIntermediateField A E =
        (RamificationTheory.ValuationSubring.restrictIntermediateField A E).valuation.valuationSubring :=
      (ValuationSubring.valuationSubring_valuation _).symm
    _ = B.valuation.valuationSubring := hsub
    _ = B := ValuationSubring.valuationSubring_valuation B

theorem decompositionSubgroup_eq_top_of_finite_separable_moduleFinite
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (hfinite :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∀ (B : ValuationSubring E)
            [Valuation.HasExtension F.valuation B.valuation],
              Module.Finite F.valuation.valuationSubring
                B.valuation.valuationSubring) :
    decompositionSubgroup K A = ⊤ :=
  decompositionSubgroup_eq_top_of_finite_separable_integral
    (K := K) F A
    (by
      intro E _ _ B _
      let : Module.Finite F.valuation.valuationSubring
          B.valuation.valuationSubring :=
        hfinite E B
      infer_instance)

theorem decompositionSubgroup_eq_top_of_finite_separable_henselianUnique
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (huniq :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∃ target : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, w} E,
            target.valuation.valuationSubring = (RamificationTheory.ValuationSubring.restrictIntermediateField A E) ∧
              ValuationTheory.DiscreteValuationField.HenselianDVF.HasUniqueValuationExtension.{u, v, u, w, u}
                F target) :
    decompositionSubgroup K A = ⊤ := by
  apply decompositionSubgroup_eq_top_of_finite_separable_restrictUnique
    (v := F.valuation) (A := A)
  intro E _ _ B _
  rcases huniq E with ⟨target, hA, htargetUnique⟩
  have htarget :
      target.valuation.valuationSubring = B := by
    have hsub :=
      ValuationTheory.DiscreteValuationField.HenselianDVF.valuationSubring_eq_of_hasUniqueValuationExtension
        F target htargetUnique B.valuation
    simpa [ValuationSubring.valuationSubring_valuation] using hsub
  exact hA.symm.trans htarget

theorem decompositionSubgroup_eq_top_of_henselianDVF_powerRoute
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (huniq :
      ∀ (E : IntermediateField K (AlgebraicClosure K))
        [FiniteDimensional K E] [Algebra.IsSeparable K E],
          ∃ target : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, w} E,
            target.valuation.valuationSubring = (RamificationTheory.ValuationSubring.restrictIntermediateField A E) ∧
              ValuationTheory.DiscreteValuationField.HenselianDVF.HasUniqueValuationExtension.{u, v, u, w, u}
                F target) :
    decompositionSubgroup K A = ⊤ :=
  decompositionSubgroup_eq_top_of_finite_separable_henselianUnique
    (K := K) F A huniq

theorem decompositionSubgroup_eq_top_of_forall_smul_eq
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : ∀ σ : Field.absoluteGaloisGroup K, σ • A = A) :
    decompositionSubgroup K A = ⊤ :=
  (decompositionSubgroup_eq_top_iff_forall_smul_eq (K := K) A).2 hA

theorem decompositionSubgroup_pointwise_smul
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : Field.absoluteGaloisGroup K) :
    decompositionSubgroup K (σ • A) =
      Subgroup.map (MulAut.conj σ).toMonoidHom
        (decompositionSubgroup K A) := by
  ext τ
  change τ ∈ MulAction.stabilizer (Field.absoluteGaloisGroup K) (σ • A) ↔
    τ ∈ Subgroup.map (MulAut.conj σ).toMonoidHom
      (MulAction.stabilizer (Field.absoluteGaloisGroup K) A)
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro hτ
    refine ⟨σ⁻¹ * τ * σ, ?_, ?_⟩
    · change (σ⁻¹ * τ * σ) • A = A
      calc
        (σ⁻¹ * τ * σ) • A = σ⁻¹ • (τ • (σ • A)) := by
          simp [smul_smul, mul_assoc]
        _ = σ⁻¹ • (σ • A) := by rw [hτ]
        _ = A := by simp [smul_smul]
    · simp [MulAut.conj_apply, mul_assoc]
  · rintro ⟨η, hη, rfl⟩
    change η • A = A at hη
    calc
      (MulAut.conj σ η) • (σ • A) =
          σ • (η • (σ⁻¹ • (σ • A))) := by
        simp [MulAut.conj_apply, smul_smul, mul_assoc]
      _ = σ • (η • A) := by simp [smul_smul]
      _ = σ • A := by rw [hη]

noncomputable abbrev inertiaSubgroup
    (A : ValuationSubring (AlgebraicClosure K)) :
    Subgroup (decompositionSubgroup K A) :=
  A.inertiaSubgroup K

noncomputable def decompositionResidueAction
    (A : ValuationSubring (AlgebraicClosure K)) :
    decompositionSubgroup K A →*
      (IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A) :=
  MulSemiringAction.toRingAut
    (decompositionSubgroup K A) (IsLocalRing.ResidueField A)

theorem inertiaSubgroup_eq_ker
    (A : ValuationSubring (AlgebraicClosure K)) :
    inertiaSubgroup K A =
      MonoidHom.ker (decompositionResidueAction K A) :=
  rfl

theorem decompositionResidueAction_ker
    (A : ValuationSubring (AlgebraicClosure K)) :
    MonoidHom.ker (decompositionResidueAction K A) =
      inertiaSubgroup K A :=
  rfl

instance inertiaSubgroup_normal
    (A : ValuationSubring (AlgebraicClosure K)) :
    (inertiaSubgroup K A).Normal := by
  rw [inertiaSubgroup_eq_ker]
  infer_instance

@[simp] theorem mem_inertiaSubgroup_iff
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : decompositionSubgroup K A) :
    σ ∈ inertiaSubgroup K A ↔
      decompositionResidueAction K A σ = 1 := by
  rw [inertiaSubgroup_eq_ker, MonoidHom.mem_ker]

theorem inertiaSubtype_mulExact_decompositionResidueAction
    (A : ValuationSubring (AlgebraicClosure K)) :
    Function.MulExact
      (inertiaSubgroup K A).subtype
      (decompositionResidueAction K A) := by
  rw [MonoidHom.mulExact_iff, decompositionResidueAction_ker]
  exact (Subgroup.range_subtype _).symm

noncomputable abbrev inertiaSubgroupInAbsolute
    (A : ValuationSubring (AlgebraicClosure K)) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  Subgroup.map (decompositionSubgroup K A).subtype (inertiaSubgroup K A)

theorem inertiaSubgroupInAbsolute_le_decompositionSubgroup
    (A : ValuationSubring (AlgebraicClosure K)) :
    inertiaSubgroupInAbsolute K A ≤ decompositionSubgroup K A := by
  rintro σ ⟨τ, _hτ, rfl⟩
  exact τ.property

theorem mem_inertiaSubgroupInAbsolute_iff
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : Field.absoluteGaloisGroup K) :
    σ ∈ inertiaSubgroupInAbsolute K A ↔
      ∃ hσ : σ ∈ decompositionSubgroup K A,
        decompositionResidueAction K A ⟨σ, hσ⟩ = 1 := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.property, (mem_inertiaSubgroup_iff K A τ).1 hτ⟩
  · rintro ⟨hσ, hres⟩
    refine ⟨⟨σ, hσ⟩, ?_, rfl⟩
    exact (mem_inertiaSubgroup_iff K A ⟨σ, hσ⟩).2 hres

theorem inertiaSubgroupInAbsolute_eq_decompositionSubgroup_iff
    (A : ValuationSubring (AlgebraicClosure K)) :
    inertiaSubgroupInAbsolute K A = decompositionSubgroup K A ↔
      decompositionResidueAction K A = 1 := by
  constructor
  · intro hA
    ext σ x
    have hmem : (σ : Field.absoluteGaloisGroup K) ∈
        inertiaSubgroupInAbsolute K A := by
      rw [hA]
      exact σ.property
    rcases (mem_inertiaSubgroupInAbsolute_iff K A σ).1 hmem with
      ⟨hσ, hres⟩
    have hσeq :
        (⟨(σ : Field.absoluteGaloisGroup K), hσ⟩ :
          decompositionSubgroup K A) = σ := by
      ext
      rfl
    have hresx := congrArg
      (fun e : IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A =>
        e x) hres
    simpa [hσeq] using hresx
  · intro hA
    ext σ
    constructor
    · intro hσ
      exact (inertiaSubgroupInAbsolute_le_decompositionSubgroup (K := K) A) hσ
    · intro hσ
      rw [mem_inertiaSubgroupInAbsolute_iff]
      exact ⟨hσ, by rw [hA]; rfl⟩

theorem inertiaSubgroupInAbsolute_eq_bot_iff_decompositionResidueAction_injective
    (A : ValuationSubring (AlgebraicClosure K)) :
    inertiaSubgroupInAbsolute K A = ⊥ ↔
      Function.Injective (decompositionResidueAction K A) := by
  rw [← MonoidHom.ker_eq_bot_iff (decompositionResidueAction K A),
    decompositionResidueAction_ker]
  constructor
  · intro hA
    exact (Subgroup.map_eq_bot_iff_of_injective
      (H := inertiaSubgroup K A)
      (f := (decompositionSubgroup K A).subtype)
      (by
        intro x y hxy
        exact Subtype.ext hxy)).1
        (by simpa [inertiaSubgroupInAbsolute] using hA)
  · intro hA
    exact (Subgroup.map_eq_bot_iff_of_injective
      (H := inertiaSubgroup K A)
      (f := (decompositionSubgroup K A).subtype)
      (by
        intro x y hxy
        exact Subtype.ext hxy)).2 hA

theorem inertiaSubgroupInAbsolute_eq_top_iff
    (A : ValuationSubring (AlgebraicClosure K)) :
    inertiaSubgroupInAbsolute K A = ⊤ ↔
      decompositionSubgroup K A = ⊤ ∧ decompositionResidueAction K A = 1 := by
  constructor
  · intro hA
    have hD : decompositionSubgroup K A = ⊤ := by
      rw [eq_top_iff]
      intro σ _hσ
      exact (inertiaSubgroupInAbsolute_le_decompositionSubgroup (K := K) A) (by
        rw [hA]
        exact Subgroup.mem_top σ)
    refine ⟨hD, ?_⟩
    rw [← inertiaSubgroupInAbsolute_eq_decompositionSubgroup_iff (K := K) A]
    rw [hA, hD]
  · rintro ⟨hD, hres⟩
    rw [eq_top_iff]
    intro σ _hσ
    rw [mem_inertiaSubgroupInAbsolute_iff]
    have hσ : σ ∈ decompositionSubgroup K A := by
      rw [hD]
      exact Subgroup.mem_top σ
    exact ⟨hσ, by rw [hres]; rfl⟩

def toDecompositionSubgroupOfEqTop
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    Field.absoluteGaloisGroup K →*
      decompositionSubgroup K A where
  toFun σ := ⟨σ, by rw [hA]; exact Subgroup.mem_top σ⟩
  map_one' := by
    ext
    rfl
  map_mul' _ _ := by
    ext
    rfl

@[simp] theorem toDecompositionSubgroupOfEqTop_coe
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    (toDecompositionSubgroupOfEqTop K A hA σ :
      Field.absoluteGaloisGroup K) = σ :=
  rfl

noncomputable def absoluteResidueActionOfDecompositionSubgroupEqTop
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    Field.absoluteGaloisGroup K →*
      (IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A) :=
  (decompositionResidueAction K A).comp
    (toDecompositionSubgroupOfEqTop K A hA)

@[simp] theorem absoluteResidueActionOfDecompositionSubgroupEqTop_apply
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    absoluteResidueActionOfDecompositionSubgroupEqTop K A hA σ =
      decompositionResidueAction K A
        (toDecompositionSubgroupOfEqTop K A hA σ) :=
  rfl

theorem absoluteResidueActionOfDecompositionSubgroupEqTop_range
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    MonoidHom.range
        (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA) =
      MonoidHom.range (decompositionResidueAction K A) := by
  ext φ
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨toDecompositionSubgroupOfEqTop K A hA σ, rfl⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨(σ : Field.absoluteGaloisGroup K), ?_⟩
    have hσeq :
        toDecompositionSubgroupOfEqTop K A hA
            (σ : Field.absoluteGaloisGroup K) = σ := by
      ext
      rfl
    simp [absoluteResidueActionOfDecompositionSubgroupEqTop, hσeq]

theorem absoluteResidueActionOfDecompositionSubgroupEqTop_ker
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    MonoidHom.ker
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA) =
        inertiaSubgroupInAbsolute K A := by
  ext σ
  rw [MonoidHom.mem_ker, mem_inertiaSubgroupInAbsolute_iff]
  constructor
  · intro hσ
    refine ⟨by rw [hA]; exact Subgroup.mem_top σ, ?_⟩
    simpa [absoluteResidueActionOfDecompositionSubgroupEqTop,
      toDecompositionSubgroupOfEqTop] using hσ
  · rintro ⟨hσD, hres⟩
    have hσeq :
        (toDecompositionSubgroupOfEqTop K A hA σ :
          decompositionSubgroup K A) = ⟨σ, hσD⟩ := by
      ext
      rfl
    simpa [absoluteResidueActionOfDecompositionSubgroupEqTop, hσeq] using hres

theorem inertiaSubgroupInAbsoluteSubtype_mulExact_absoluteResidueActionOfDecompositionSubgroupEqTop
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    Function.MulExact
      (inertiaSubgroupInAbsolute K A).subtype
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA) := by
  rw [MonoidHom.mulExact_iff,
    absoluteResidueActionOfDecompositionSubgroupEqTop_ker]
  exact (Subgroup.range_subtype _).symm

noncomputable def absoluteResidueActionOfHenselianDVF
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (hA : decompositionSubgroup K A = ⊤) :
    MonoidHom (Field.absoluteGaloisGroup K)
      (RingEquiv (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A)) :=
  absoluteResidueActionOfDecompositionSubgroupEqTop K A hA

@[simp] theorem absoluteResidueActionOfHenselianDVF_apply
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (hA : decompositionSubgroup K A = ⊤)
    (sigma : Field.absoluteGaloisGroup K) :
    absoluteResidueActionOfHenselianDVF K F A hA sigma =
      absoluteResidueActionOfDecompositionSubgroupEqTop K A hA sigma :=
  rfl

theorem absoluteResidueActionOfHenselianDVF_ker
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (hA : decompositionSubgroup K A = ⊤) :
    MonoidHom.ker (absoluteResidueActionOfHenselianDVF K F A hA) =
      inertiaSubgroupInAbsolute K A :=
  absoluteResidueActionOfDecompositionSubgroupEqTop_ker K A hA

theorem inertiaSubgroupInAbsoluteSubtype_mulExact_absoluteResidueActionOfHenselianDVF
    (F : ValuationTheory.DiscreteValuationField.HenselianDVF.{u, v} K)
    (A : ValuationSubring (AlgebraicClosure K))
    [Valuation.HasExtension F.valuation A.valuation]
    (hA : decompositionSubgroup K A = ⊤) :
    Function.MulExact
      (inertiaSubgroupInAbsolute K A).subtype
      (absoluteResidueActionOfHenselianDVF K F A hA) := by
  rw [MonoidHom.mulExact_iff,
    absoluteResidueActionOfHenselianDVF_ker]
  exact (Subgroup.range_subtype _).symm

theorem absoluteResidueActionOfDecompositionSubgroupEqTop_eq_one_iff_mem_inertia
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    absoluteResidueActionOfDecompositionSubgroupEqTop K A hA σ = 1 ↔
      σ ∈ inertiaSubgroupInAbsolute K A := by
  rw [← MonoidHom.mem_ker,
    absoluteResidueActionOfDecompositionSubgroupEqTop_ker]

theorem absoluteResidueActionOfDecompositionSubgroupEqTop_eq_iff_div_mem_inertia
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ τ : Field.absoluteGaloisGroup K) :
    absoluteResidueActionOfDecompositionSubgroupEqTop K A hA σ =
        absoluteResidueActionOfDecompositionSubgroupEqTop K A hA τ ↔
      σ / τ ∈ inertiaSubgroupInAbsolute K A := by
  rw [← absoluteResidueActionOfDecompositionSubgroupEqTop_ker
      (K := K) A hA]
  exact (MonoidHom.div_mem_ker_iff
    (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA)).symm

theorem inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    (inertiaSubgroupInAbsolute K A).Normal := by
  rw [← absoluteResidueActionOfDecompositionSubgroupEqTop_ker K A hA]
  infer_instance

theorem absoluteResidueActionOfDecompositionSubgroupEqTop_eq_iff_inv_mul_mem_inertia
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ τ : Field.absoluteGaloisGroup K) :
    absoluteResidueActionOfDecompositionSubgroupEqTop K A hA σ =
        absoluteResidueActionOfDecompositionSubgroupEqTop K A hA τ ↔
      τ⁻¹ * σ ∈ inertiaSubgroupInAbsolute K A := by
  rw [absoluteResidueActionOfDecompositionSubgroupEqTop_eq_iff_div_mem_inertia
    (K := K) A hA σ τ]
  simpa [div_eq_mul_inv] using
    ((inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top
        (K := K) A hA).mem_comm_iff (a := σ) (b := τ⁻¹))

theorem absoluteResidueActionOfDecompositionSubgroupEqTop_injective_iff_inertia_eq_bot
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    Function.Injective
        (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA) ↔
      inertiaSubgroupInAbsolute K A = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff
    (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA),
    absoluteResidueActionOfDecompositionSubgroupEqTop_ker]

noncomputable def absoluteQuotientKernelEquivResidueActionRangeOfDecompositionSubgroupEqTop
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    Field.absoluteGaloisGroup K ⧸
        MonoidHom.ker
          (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA) ≃*
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).range :=
  QuotientGroup.quotientKerEquivRange
    (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA)

@[simp] theorem absoluteQuotientKernelEquivResidueActionRangeOfDecompositionSubgroupEqTop_mk
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    absoluteQuotientKernelEquivResidueActionRangeOfDecompositionSubgroupEqTop
        K A hA
        (QuotientGroup.mk'
          (MonoidHom.ker
            (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA)) σ) =
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).rangeRestrict
        σ :=
  rfl

noncomputable def absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤) :
    letI : (inertiaSubgroupInAbsolute K A).Normal :=
      inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
    Field.absoluteGaloisGroup K ⧸ inertiaSubgroupInAbsolute K A ≃*
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).range := by
  letI : (inertiaSubgroupInAbsolute K A).Normal :=
    inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
  exact (QuotientGroup.quotientMulEquivOfEq
      (absoluteResidueActionOfDecompositionSubgroupEqTop_ker K A hA).symm).trans
    (absoluteQuotientKernelEquivResidueActionRangeOfDecompositionSubgroupEqTop K A hA)

@[simp] theorem absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop_mk
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    letI : (inertiaSubgroupInAbsolute K A).Normal :=
      inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
    absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop
        K A hA
        (QuotientGroup.mk' (inertiaSubgroupInAbsolute K A) σ) =
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).rangeRestrict
        σ := by
  let : (inertiaSubgroupInAbsolute K A).Normal :=
    inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
  change
    absoluteQuotientKernelEquivResidueActionRangeOfDecompositionSubgroupEqTop
        K A hA
        (QuotientGroup.mk'
          (MonoidHom.ker
            (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA)) σ) =
      (absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).rangeRestrict σ
  rfl

@[simp] theorem absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop_symm_rangeRestrict
    (A : ValuationSubring (AlgebraicClosure K))
    (hA : decompositionSubgroup K A = ⊤)
    (σ : Field.absoluteGaloisGroup K) :
    letI : (inertiaSubgroupInAbsolute K A).Normal :=
      inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
    (absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop
        K A hA).symm
        ((absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).rangeRestrict
          σ) =
      QuotientGroup.mk' (inertiaSubgroupInAbsolute K A) σ := by
  let : (inertiaSubgroupInAbsolute K A).Normal :=
    inertiaSubgroupInAbsolute_normal_of_decompositionSubgroup_eq_top K A hA
  apply
    (absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop
      K A hA).injective
  rw [absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop_mk]
  exact
    (absoluteQuotientInertiaEquivResidueActionRangeOfDecompositionSubgroupEqTop
      K A hA).apply_symm_apply
      ((absoluteResidueActionOfDecompositionSubgroupEqTop K A hA).rangeRestrict σ)

noncomputable def decompositionQuotientInertiaEquivResidueActionRange
    (A : ValuationSubring (AlgebraicClosure K)) :
    decompositionSubgroup K A ⧸ inertiaSubgroup K A ≃*
      (decompositionResidueAction K A).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (decompositionResidueAction_ker K A).symm).trans
    (QuotientGroup.quotientKerEquivRange
      (decompositionResidueAction K A))

@[simp] theorem decompositionQuotientInertiaEquivResidueActionRange_mk
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : decompositionSubgroup K A) :
    decompositionQuotientInertiaEquivResidueActionRange K A
        (QuotientGroup.mk' (inertiaSubgroup K A) σ) =
      (decompositionResidueAction K A).rangeRestrict σ :=
  rfl

@[simp] theorem decompositionQuotientInertiaEquivResidueActionRange_symm_rangeRestrict
    (A : ValuationSubring (AlgebraicClosure K))
    (σ : decompositionSubgroup K A) :
    (decompositionQuotientInertiaEquivResidueActionRange K A).symm
        ((decompositionResidueAction K A).rangeRestrict σ) =
      QuotientGroup.mk' (inertiaSubgroup K A) σ := by
  apply (decompositionQuotientInertiaEquivResidueActionRange K A).injective
  rw [decompositionQuotientInertiaEquivResidueActionRange_mk]
  exact (decompositionQuotientInertiaEquivResidueActionRange K A).apply_symm_apply
    ((decompositionResidueAction K A).rangeRestrict σ)

end AbsoluteRamification

end absoluteGaloisGroup
end Field

end

end RamificationTheory
end


-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCoreBase.BasicFactors
section
noncomputable section

noncomputable local instance instanceBasicFactors1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

def formalLogOnePlusProductArgumentBasicFactor
    (m : Fin 2 →₀ ℕ) : Prop :=
  m = Finsupp.single (0 : Fin 2) 1 ∨
    m = Finsupp.single (1 : Fin 2) 1 ∨
      m =
        Finsupp.single (0 : Fin 2) 1 +
          Finsupp.single (1 : Fin 2) 1

noncomputable def formalLogOnePlusProductArgumentBasicFactorFinset :
    Finset (Fin 2 →₀ ℕ) := by
  classical
  exact
    {Finsupp.single (0 : Fin 2) 1,
      Finsupp.single (1 : Fin 2) 1,
      Finsupp.single (0 : Fin 2) 1 +
        Finsupp.single (1 : Fin 2) 1}

theorem mem_formalLogOnePlusProductArgumentBasicFactorFinset
    {m : Fin 2 →₀ ℕ} :
    m ∈ formalLogOnePlusProductArgumentBasicFactorFinset ↔
      formalLogOnePlusProductArgumentBasicFactor m := by
  classical
  simp [formalLogOnePlusProductArgumentBasicFactorFinset,
    formalLogOnePlusProductArgumentBasicFactor]

@[simp] theorem formalLogOnePlusProductArgumentBasicFactorFinset_card :
    formalLogOnePlusProductArgumentBasicFactorFinset.card = 3 := by
  classical
  simp [formalLogOnePlusProductArgumentBasicFactorFinset,
    finsupp_fin_two_single_left_ne_single_right]

def formalLogOnePlusProductArgumentBasicFactorLabel
    (m : Fin 2 →₀ ℕ) : Fin 3 :=
  if m = Finsupp.single (0 : Fin 2) 1 then 0
  else if m = Finsupp.single (1 : Fin 2) 1 then 1
  else 2

@[simp] theorem formalLogOnePlusProductArgumentBasicFactorLabel_left :
    formalLogOnePlusProductArgumentBasicFactorLabel
        (Finsupp.single (0 : Fin 2) 1) = 0 := by
  simp [formalLogOnePlusProductArgumentBasicFactorLabel]

@[simp] theorem formalLogOnePlusProductArgumentBasicFactorLabel_right :
    formalLogOnePlusProductArgumentBasicFactorLabel
        (Finsupp.single (1 : Fin 2) 1) = 1 := by
  simp [formalLogOnePlusProductArgumentBasicFactorLabel,
    finsupp_fin_two_single_left_ne_single_right.symm]

@[simp] theorem formalLogOnePlusProductArgumentBasicFactorLabel_mixed :
    formalLogOnePlusProductArgumentBasicFactorLabel
        (Finsupp.single (0 : Fin 2) 1 +
          Finsupp.single (1 : Fin 2) 1) = 2 := by
  simp [formalLogOnePlusProductArgumentBasicFactorLabel,
    finsupp_fin_two_single_left_ne_mixed.symm,
    finsupp_fin_two_single_right_ne_mixed.symm]

theorem formalLogOnePlusProductArgumentBasicFactorLabel_eq_zero
    {m : Fin 2 →₀ ℕ} :
    formalLogOnePlusProductArgumentBasicFactorLabel m = (0 : Fin 3) ↔
      m = Finsupp.single (0 : Fin 2) 1 := by
  unfold formalLogOnePlusProductArgumentBasicFactorLabel
  by_cases hleft : m = Finsupp.single (0 : Fin 2) 1
  · simp [hleft]
  · by_cases hright : m = Finsupp.single (1 : Fin 2) 1
    · simp [hright]
    · simp [hleft, hright]

theorem formalLogOnePlusProductArgumentBasicFactorLabel_eq_one
    {m : Fin 2 →₀ ℕ} :
    formalLogOnePlusProductArgumentBasicFactorLabel m = (1 : Fin 3) ↔
      m = Finsupp.single (1 : Fin 2) 1 := by
  unfold formalLogOnePlusProductArgumentBasicFactorLabel
  by_cases hleft : m = Finsupp.single (0 : Fin 2) 1
  · simp [hleft, finsupp_fin_two_single_left_ne_single_right]
  · by_cases hright : m = Finsupp.single (1 : Fin 2) 1
    · have hrightLeft :
          Finsupp.single (1 : Fin 2) 1 ≠
            Finsupp.single (0 : Fin 2) 1 :=
        finsupp_fin_two_single_left_ne_single_right.symm
      simp [hright, hrightLeft]
    · simp [hleft, hright]

noncomputable def formalLogOnePlusProductArgumentBasicFactorProductChoices
    (q : ℕ) : Finset (ℕ →₀ (Fin 2 →₀ ℕ)) := by
  classical
  exact
    (Finset.range q).finsupp
      (fun _ => formalLogOnePlusProductArgumentBasicFactorFinset)

theorem mem_formalLogOnePlusProductArgumentBasicFactorProductChoices
    {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)} :
    l ∈ formalLogOnePlusProductArgumentBasicFactorProductChoices q ↔
      l.support ⊆ Finset.range q ∧
        ∀ i ∈ Finset.range q,
          formalLogOnePlusProductArgumentBasicFactor (l i) := by
  classical
  rw [formalLogOnePlusProductArgumentBasicFactorProductChoices,
    Finset.mem_finsupp_iff]
  constructor
  · intro h
    exact
      ⟨h.1, fun i hi =>
        mem_formalLogOnePlusProductArgumentBasicFactorFinset.1
          (h.2 i hi)⟩
  · intro h
    exact
      ⟨h.1, fun i hi =>
        mem_formalLogOnePlusProductArgumentBasicFactorFinset.2
          (h.2 i hi)⟩

theorem formalLogOnePlusProductArgumentBasicFactorProductChoices_card
    (q : ℕ) :
    (formalLogOnePlusProductArgumentBasicFactorProductChoices q).card =
      3 ^ q := by
  classical
  rw [formalLogOnePlusProductArgumentBasicFactorProductChoices,
    Finset.card_finsupp]
  simp

noncomputable def formalLogOnePlusProductArgumentBasicFactorChoices
    (q : ℕ) (e : Fin 2 →₀ ℕ) :
    Finset (ℕ →₀ (Fin 2 →₀ ℕ)) := by
  classical
  exact
    (Finset.finsuppAntidiag (Finset.range q) e).filter
      (fun l : ℕ →₀ (Fin 2 →₀ ℕ) =>
        ∀ i ∈ Finset.range q,
          formalLogOnePlusProductArgumentBasicFactor (l i))

theorem mem_formalLogOnePlusProductArgumentBasicFactorChoices
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)} :
    l ∈ formalLogOnePlusProductArgumentBasicFactorChoices q e ↔
      l ∈ Finset.finsuppAntidiag (Finset.range q) e ∧
        ∀ i ∈ Finset.range q,
          formalLogOnePlusProductArgumentBasicFactor (l i) := by
  classical
  simp [formalLogOnePlusProductArgumentBasicFactorChoices]

theorem formalLogOnePlusProductArgumentBasicFactorChoices_card_le_three_pow
    (q : ℕ) (e : Fin 2 →₀ ℕ) :
    (formalLogOnePlusProductArgumentBasicFactorChoices q e).card ≤ 3 ^ q := by
  classical
  calc
    (formalLogOnePlusProductArgumentBasicFactorChoices q e).card ≤
        (formalLogOnePlusProductArgumentBasicFactorProductChoices q).card := by
      apply Finset.card_le_card
      intro l hl
      rw [mem_formalLogOnePlusProductArgumentBasicFactorProductChoices]
      rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
      exact ⟨(Finset.mem_finsuppAntidiag.mp hl.1).2, hl.2⟩
    _ = 3 ^ q :=
      formalLogOnePlusProductArgumentBasicFactorProductChoices_card q

def formalLogOnePlusProductArgumentLeftChoiceCount
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : ℕ :=
  ∑ i ∈ Finset.range q,
    if l i = Finsupp.single (0 : Fin 2) 1 then 1 else 0

def formalLogOnePlusProductArgumentRightChoiceCount
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : ℕ :=
  ∑ i ∈ Finset.range q,
    if l i = Finsupp.single (1 : Fin 2) 1 then 1 else 0

def formalLogOnePlusProductArgumentMixedChoiceCount
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : ℕ :=
  ∑ i ∈ Finset.range q,
    if l i =
        Finsupp.single (0 : Fin 2) 1 +
          Finsupp.single (1 : Fin 2) 1
    then 1 else 0

def formalLogOnePlusProductArgumentBasicFactorLabelCount
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) (j : Fin 3) : ℕ :=
  ∑ i ∈ Finset.range q,
    if formalLogOnePlusProductArgumentBasicFactorLabel (l i) = j
    then 1 else 0

theorem formalLogOnePlusProductArgument_leftChoiceCount_eq_labelCount_zero
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) :
    formalLogOnePlusProductArgumentLeftChoiceCount q l =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 := by
  classical
  rw [formalLogOnePlusProductArgumentLeftChoiceCount,
    formalLogOnePlusProductArgumentBasicFactorLabelCount]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hleft : l i = Finsupp.single (0 : Fin 2) 1
  · simp [hleft]
  · have hlabel :
        formalLogOnePlusProductArgumentBasicFactorLabel (l i) ≠
          (0 : Fin 3) := by
      intro hzero
      exact hleft
        (formalLogOnePlusProductArgumentBasicFactorLabel_eq_zero.1 hzero)
    simp [hleft, hlabel]

theorem formalLogOnePlusProductArgument_rightChoiceCount_eq_labelCount_one
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) :
    formalLogOnePlusProductArgumentRightChoiceCount q l =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 := by
  classical
  rw [formalLogOnePlusProductArgumentRightChoiceCount,
    formalLogOnePlusProductArgumentBasicFactorLabelCount]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hright : l i = Finsupp.single (1 : Fin 2) 1
  · simp [hright]
  · have hlabel :
        formalLogOnePlusProductArgumentBasicFactorLabel (l i) ≠
          (1 : Fin 3) := by
      intro hone
      exact hright
        (formalLogOnePlusProductArgumentBasicFactorLabel_eq_one.1 hone)
    simp [hright, hlabel]

theorem formalLogOnePlusProductArgument_mixedChoiceCount_eq_labelCount_two
    {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentMixedChoiceCount q l =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 := by
  classical
  rw [formalLogOnePlusProductArgumentMixedChoiceCount,
    formalLogOnePlusProductArgumentBasicFactorLabelCount]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hmixed :
      l i =
        Finsupp.single (0 : Fin 2) 1 +
          Finsupp.single (1 : Fin 2) 1
  · simp [hmixed]
  · have hlabel :
        formalLogOnePlusProductArgumentBasicFactorLabel (l i) ≠
          (2 : Fin 3) := by
      intro htwo
      rcases hbasic i hi with hleft | hright | hmixed'
      · rw [hleft] at htwo
        simp at htwo
      · rw [hright] at htwo
        simp at htwo
      · exact hmixed hmixed'
    simp [hmixed, hlabel]

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.Ramification.HilbertRamification.ResidueExactSequence
section
namespace RamificationTheory

noncomputable section

universe u v

namespace HilbertRamification
namespace ValuationSubring

open scoped Pointwise Topology

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
variable [IsGalois K L]

abbrev decompositionFixedSubring (A : ValuationSubring L) : Subring A :=
  FixedPoints.subring A (decompositionGroup K A)

abbrev decompositionFixedMaximalIdeal (A : ValuationSubring L) :
    Ideal (decompositionFixedSubring K A) :=
  (IsLocalRing.maximalIdeal A).comap (decompositionFixedSubring K A).subtype

abbrev decompositionResidueField (A : ValuationSubring L) :=
  decompositionFixedSubring K A ⧸ decompositionFixedMaximalIdeal K A

abbrev selectedResidueField (A : ValuationSubring L) :=
  IsLocalRing.ResidueField A

abbrev decompositionFieldValuationSubring
    (A : ValuationSubring L) :
    ValuationSubring (decompositionField K A) :=
  A.comap (decompositionField K A).val

def decompositionFieldValuationSubringEquivFixedSubring
    (A : ValuationSubring L) :
    decompositionFieldValuationSubring K A ≃+*
      decompositionFixedSubring K A where
  toFun z :=
    ⟨⟨((z : decompositionField K A) : L), z.property⟩, by
      intro sigma
      apply Subtype.ext
      change ((sigma : decompositionGroup K A) : L ≃ₐ[K] L)
          ((z : decompositionField K A) : L) =
        ((z : decompositionField K A) : L)
      exact (IntermediateField.mem_fixedField_iff
        (H := decompositionGroup K A) ((z : decompositionField K A) : L)).mp
          (z : decompositionField K A).property
          (sigma : L ≃ₐ[K] L) sigma.property⟩
  invFun r := by
    let z : decompositionField K A :=
      ⟨((r : A) : L), by
        rw [IntermediateField.mem_fixedField_iff]
        intro sigma hsigma
        have hr := r.property ⟨sigma, hsigma⟩
        exact congrArg Subtype.val hr⟩
    exact ⟨z, r.val.property⟩
  left_inv z := by ext; rfl
  right_inv r := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

instance decompositionFixedSubring.instIsLocalRing
    (A : ValuationSubring L) :
    IsLocalRing (decompositionFixedSubring K A) :=
  (decompositionFieldValuationSubringEquivFixedSubring (K := K) A).isLocalRing

private theorem decompositionGroup_action_locallyConstant
    (A : ValuationSubring L) (a : A) :
    IsLocallyConstant (fun g : decompositionGroup K A ↦ g • a) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro sigma
  let E : IntermediateField K L := IntermediateField.adjoin K {(a : L)}
  let : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (a : L))
  let U : Set (decompositionGroup K A) :=
    ((↑) : decompositionGroup K A → (L ≃ₐ[K] L)) ⁻¹'
      (((sigma : L ≃ₐ[K] L)) • (E.fixingSubgroup : Set (L ≃ₐ[K] L)))
  refine ⟨U, E.fixingSubgroup_isOpen.smul
      (sigma : L ≃ₐ[K] L) |>.preimage continuous_subtype_val, ?_, ?_⟩
  · exact ⟨1, E.fixingSubgroup.one_mem, by simp⟩
  · intro tau htau
    rcases htau with ⟨g, hg, heq⟩
    have hga : g (a : L) = (a : L) :=
      (IntermediateField.mem_fixingSubgroup_iff E g).mp hg (a : L)
        (IntermediateField.subset_adjoin (F := K) (S := {(a : L)}) (by simp))
    apply Subtype.ext
    change (((tau : decompositionGroup K A) : L ≃ₐ[K] L) (a : L)) =
      (((sigma : decompositionGroup K A) : L ≃ₐ[K] L) (a : L))
    rw [← heq]
    simp [AlgEquiv.mul_apply, hga]

private theorem decompositionGroup_continuousSMul
    (A : ValuationSubring L) :
    letI : TopologicalSpace A := ⊥
    ContinuousSMul (decompositionGroup K A) A := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  constructor
  rw [continuous_prod_of_discrete_right]
  intro a
  exact (decompositionGroup_action_locallyConstant (K := K) A a).continuous

private theorem decompositionGroup_compactSpace
    (A : ValuationSubring L) :
    CompactSpace (decompositionGroup K A) := by
  have hc : IsCompact (decompositionGroup K A : Set (L ≃ₐ[K] L)) :=
    (decompositionGroup_isClosed K A).isCompact
  exact isCompact_iff_compactSpace.mp hc

omit [IsGalois K L] in
private theorem decompositionFixedSubring_smulCommClass
    (A : ValuationSubring L) :
    SMulCommClass (decompositionGroup K A)
      (decompositionFixedSubring K A) A := by
  constructor
  intro g r x
  change g • ((r : A) * x) = (r : A) * (g • x)
  rw [smul_mul', r.property g]

omit [IsGalois K L] in
private theorem decompositionFixedSubring_isInvariant
    (A : ValuationSubring L) :
    Algebra.IsInvariant (decompositionFixedSubring K A) A
      (decompositionGroup K A) := by
  constructor
  intro x hx
  exact ⟨⟨x, hx⟩, rfl⟩

instance decompositionFixedSubring.instSMulCommClass
    (A : ValuationSubring L) :
    SMulCommClass (decompositionGroup K A)
      (decompositionFixedSubring K A) A :=
  decompositionFixedSubring_smulCommClass (K := K) A

instance decompositionFixedSubring.instIsInvariant
    (A : ValuationSubring L) :
    Algebra.IsInvariant (decompositionFixedSubring K A) A
      (decompositionGroup K A) :=
  decompositionFixedSubring_isInvariant (K := K) A

private theorem decompositionFixedMaximalIdeal_isMaximal
    (A : ValuationSubring L) :
    (decompositionFixedMaximalIdeal K A).IsMaximal := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : CompactSpace (decompositionGroup K A) :=
    decompositionGroup_compactSpace (K := K) A
  let : ContinuousSMul (decompositionGroup K A) A :=
    decompositionGroup_continuousSMul (K := K) A
  let : SMulCommClass (decompositionGroup K A)
      (decompositionFixedSubring K A) A :=
    decompositionFixedSubring_smulCommClass (K := K) A
  let : Algebra.IsInvariant (decompositionFixedSubring K A) A
      (decompositionGroup K A) :=
    decompositionFixedSubring_isInvariant (K := K) A
  let : Algebra.IsIntegral (decompositionFixedSubring K A) A :=
    Algebra.IsInvariant.isIntegral_of_profinite
      (G := decompositionGroup K A)
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
    (decompositionFixedSubring K A).subtype
    (fun x => Algebra.IsIntegral.isIntegral x)
    (IsLocalRing.maximalIdeal A)

instance decompositionFixedMaximalIdeal.instIsMaximal
    (A : ValuationSubring L) :
    (decompositionFixedMaximalIdeal K A).IsMaximal :=
  decompositionFixedMaximalIdeal_isMaximal (K := K) A

theorem decompositionFixedMaximalIdeal_eq_maximalIdeal
    (A : ValuationSubring L) :
    decompositionFixedMaximalIdeal K A =
      IsLocalRing.maximalIdeal (decompositionFixedSubring K A) :=
  IsLocalRing.eq_maximalIdeal
    (decompositionFixedMaximalIdeal.instIsMaximal (K := K) A)

def decompositionFieldResidueEquiv
    (A : ValuationSubring L) :
    IsLocalRing.ResidueField (decompositionFieldValuationSubring K A) ≃+*
      decompositionResidueField K A :=
  (IsLocalRing.ResidueField.mapEquiv
      (decompositionFieldValuationSubringEquivFixedSubring (K := K) A)).trans
    (Ideal.quotientEquivAlgOfEq ℤ
      (decompositionFixedMaximalIdeal_eq_maximalIdeal (K := K) A).symm).toRingEquiv

instance selectedMaximalIdeal.instLiesOver
    (A : ValuationSubring L) :
    (IsLocalRing.maximalIdeal A).LiesOver
      (decompositionFixedMaximalIdeal K A) := by
  constructor
  rfl

noncomputable instance decompositionResidueField.instField
    (A : ValuationSubring L) :
    Field (decompositionResidueField K A) :=
  Ideal.Quotient.field (decompositionFixedMaximalIdeal K A)

noncomputable instance selectedResidueField.instAlgebra
    (A : ValuationSubring L) :
    Algebra (decompositionResidueField K A) (selectedResidueField A) :=
  Ideal.Quotient.algebraQuotientOfLEComap
    (le_of_eq ((IsLocalRing.maximalIdeal A).over_def
      (decompositionFixedMaximalIdeal K A)))

omit [IsGalois K L] in

theorem decompositionGroup_maximalIdeal_stabilizer_eq_top
    (A : ValuationSubring L) :
    MulAction.stabilizer (decompositionGroup K A)
        (IsLocalRing.maximalIdeal A) = ⊤ := by
  apply top_unique
  intro sigma _hsigma
  change sigma • IsLocalRing.maximalIdeal A = IsLocalRing.maximalIdeal A
  apply Ideal.ext
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  simp only [IsLocalRing.mem_maximalIdeal]
  constructor
  · intro hnonunit hx
    apply hnonunit
    simpa using hx.map (MulSemiringAction.toRingAut
      (decompositionGroup K A) A sigma⁻¹)
  · intro hnonunit hx
    apply hnonunit
    simpa using hx.map (MulSemiringAction.toRingAut
      (decompositionGroup K A) A sigma)

def decompositionGroupToMaximalIdealStabilizer
    (A : ValuationSubring L) :
    decompositionGroup K A →*
      MulAction.stabilizer (decompositionGroup K A)
        (IsLocalRing.maximalIdeal A) where
  toFun sigma := ⟨sigma, by
    rw [decompositionGroup_maximalIdeal_stabilizer_eq_top (K := K) A]
    exact Subgroup.mem_top sigma⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def decompositionGroupResidueAction
    (A : ValuationSubring L) :
    decompositionGroup K A →*
      (selectedResidueField A ≃ₐ[decompositionResidueField K A]
        selectedResidueField A) :=
  (Ideal.Quotient.stabilizerHom
      (IsLocalRing.maximalIdeal A)
      (decompositionFixedMaximalIdeal K A)
      (decompositionGroup K A)).comp
    (decompositionGroupToMaximalIdealStabilizer (K := K) A)

omit [IsGalois K L] in

@[simp] theorem decompositionGroupResidueAction_residue
    (A : ValuationSubring L)
    (sigma : decompositionGroup K A) (x : A) :
    decompositionGroupResidueAction (K := K) A sigma
        (IsLocalRing.residue A x) =
      IsLocalRing.residue A (sigma • x) :=
  rfl

def decompositionFieldResidueMapToSelected
    (A : ValuationSubring L) :
    IsLocalRing.ResidueField (decompositionFieldValuationSubring K A) →+*
      selectedResidueField A :=
  (algebraMap (decompositionResidueField K A)
      (selectedResidueField A)).comp
    (decompositionFieldResidueEquiv (K := K) A).toRingHom

theorem decompositionGroupResidueAction_commutes_decompositionFieldResidue
    (A : ValuationSubring L)
    (sigma : decompositionGroup K A)
    (x : IsLocalRing.ResidueField
      (decompositionFieldValuationSubring K A)) :
    decompositionGroupResidueAction (K := K) A sigma
        (decompositionFieldResidueMapToSelected (K := K) A x) =
      decompositionFieldResidueMapToSelected (K := K) A x := by
  exact (decompositionGroupResidueAction (K := K) A sigma).commutes
    (decompositionFieldResidueEquiv (K := K) A x)

omit [IsGalois K L] in

theorem decompositionGroupResidueAction_ker
    (A : ValuationSubring L) :
    MonoidHom.ker (decompositionGroupResidueAction (K := K) A) =
      inertiaGroup K A := by
  ext sigma
  rw [MonoidHom.mem_ker, ← residueAction_ker (K := K) A,
    MonoidHom.mem_ker]
  constructor
  · intro hsigma
    ext y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have h := DFunLike.congr_fun hsigma (IsLocalRing.residue A x)
    exact h
  · intro hsigma
    apply AlgEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have h := DFunLike.congr_fun hsigma (IsLocalRing.residue A x)
    exact h

theorem decompositionGroupResidueAction_surjective
    (A : ValuationSubring L) :
    Function.Surjective (decompositionGroupResidueAction (K := K) A) := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : CompactSpace (decompositionGroup K A) :=
    decompositionGroup_compactSpace (K := K) A
  let : ContinuousSMul (decompositionGroup K A) A :=
    decompositionGroup_continuousSMul (K := K) A
  let : SMulCommClass (decompositionGroup K A)
      (decompositionFixedSubring K A) A :=
    decompositionFixedSubring_smulCommClass (K := K) A
  let : Algebra.IsInvariant (decompositionFixedSubring K A) A
      (decompositionGroup K A) :=
    decompositionFixedSubring_isInvariant (K := K) A
  intro sigma
  obtain ⟨tau, htau⟩ :=
    Ideal.Quotient.stabilizerHom_surjective_of_profinite
      (G := decompositionGroup K A)
      (decompositionFixedMaximalIdeal K A)
      (IsLocalRing.maximalIdeal A) sigma
  refine ⟨tau.1, ?_⟩
  have htau_eq :
      decompositionGroupToMaximalIdealStabilizer (K := K) A tau.1 = tau := by
    apply Subtype.ext
    rfl
  change
    Ideal.Quotient.stabilizerHom
        (IsLocalRing.maximalIdeal A)
        (decompositionFixedMaximalIdeal K A)
        (decompositionGroup K A)
        (decompositionGroupToMaximalIdealStabilizer (K := K) A tau.1) =
      sigma
  rw [htau_eq]
  exact htau

instance decompositionResidueExtension_normal
    (A : ValuationSubring L) :
    Normal (decompositionResidueField K A) (selectedResidueField A) := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : CompactSpace (decompositionGroup K A) :=
    decompositionGroup_compactSpace (K := K) A
  let : ContinuousSMul (decompositionGroup K A) A :=
    decompositionGroup_continuousSMul (K := K) A
  let : SMulCommClass (decompositionGroup K A)
      (decompositionFixedSubring K A) A :=
    decompositionFixedSubring_smulCommClass (K := K) A
  let : Algebra.IsInvariant (decompositionFixedSubring K A) A
      (decompositionGroup K A) :=
    decompositionFixedSubring_isInvariant (K := K) A
  exact RamificationTheory.Ideal.Quotient.normal_of_profinite
    (G := decompositionGroup K A)
    (decompositionFixedMaximalIdeal K A)
    (IsLocalRing.maximalIdeal A)

omit [IsGalois K L] in

theorem inertiaGroup_mulExact_decompositionGroupResidueAction
    (A : ValuationSubring L) :
    Function.MulExact (inertiaGroup K A).subtype
      (decompositionGroupResidueAction (K := K) A) := by
  rw [MonoidHom.mulExact_iff, decompositionGroupResidueAction_ker]
  exact (Subgroup.range_subtype _).symm

theorem decompositionGroupResidueAction_shortExact
    (A : ValuationSubring L) :
    Function.Injective (inertiaGroup K A).subtype ∧
      Function.MulExact (inertiaGroup K A).subtype
        (decompositionGroupResidueAction (K := K) A) ∧
      Function.Surjective (decompositionGroupResidueAction (K := K) A) := by
  exact ⟨Subtype.coe_injective,
    inertiaGroup_mulExact_decompositionGroupResidueAction (K := K) A,
    decompositionGroupResidueAction_surjective (K := K) A⟩

def decompositionQuotientEquivResidueGalois
    (A : ValuationSubring L) :
    decompositionGroup K A ⧸ inertiaGroup K A ≃*
      (selectedResidueField A ≃ₐ[decompositionResidueField K A]
        selectedResidueField A) :=
  (QuotientGroup.quotientMulEquivOfEq
      (decompositionGroupResidueAction_ker (K := K) A).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (decompositionGroupResidueAction (K := K) A)
      (decompositionGroupResidueAction_surjective (K := K) A))

@[simp] theorem decompositionQuotientEquivResidueGalois_mk
    (A : ValuationSubring L) (sigma : decompositionGroup K A) :
    decompositionQuotientEquivResidueGalois (K := K) A
        (QuotientGroup.mk' (inertiaGroup K A) sigma) =
      decompositionGroupResidueAction (K := K) A sigma := by
  exact QuotientGroup.kerLift_mk (decompositionGroupResidueAction (K := K) A) sigma

end ValuationSubring
end HilbertRamification

end

end RamificationTheory
end


-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCoreBase.ChoiceCountSystem
section
noncomputable section

noncomputable local instance instanceChoiceCountSystem1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

noncomputable def formalLogOnePlusProductArgumentBasicFactorLabelCountChoices
    (q : ℕ) (e : Fin 2 →₀ ℕ) :
    Finset (ℕ →₀ (Fin 2 →₀ ℕ)) :=
  (formalLogOnePlusProductArgumentBasicFactorProductChoices q).filter
    (fun l =>
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 =
          q - e (1 : Fin 2) ∧
        formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 =
          q - e (0 : Fin 2) ∧
          formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 =
            e (0 : Fin 2) + e (1 : Fin 2) - q)

theorem mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)} :
    l ∈ formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e ↔
      l ∈ formalLogOnePlusProductArgumentBasicFactorProductChoices q ∧
        formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 =
            q - e (1 : Fin 2) ∧
          formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 =
            q - e (0 : Fin 2) ∧
            formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 =
              e (0 : Fin 2) + e (1 : Fin 2) - q := by
  classical
  simp [formalLogOnePlusProductArgumentBasicFactorLabelCountChoices]

theorem formalLogOnePlusProductArgumentBasicFactor_left_coord
    {m : Fin 2 →₀ ℕ}
    (hm : formalLogOnePlusProductArgumentBasicFactor m) :
    m (0 : Fin 2) =
      (if m = Finsupp.single (0 : Fin 2) 1 then 1 else 0) +
        (if m =
            Finsupp.single (0 : Fin 2) 1 +
              Finsupp.single (1 : Fin 2) 1
          then 1 else 0) := by
  rcases hm with hleft | hright | hmixed
  · simp [hleft]
  · have hrightLeft :
        Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (0 : Fin 2) 1 :=
      finsupp_fin_two_single_left_ne_single_right.symm
    simp [hright, hrightLeft]
  · have hmixedLeft :
        Finsupp.single (0 : Fin 2) 1 +
            Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (0 : Fin 2) 1 :=
      finsupp_fin_two_single_left_ne_mixed.symm
    simp [hmixed, hmixedLeft]

theorem formalLogOnePlusProductArgumentBasicFactor_right_coord
    {m : Fin 2 →₀ ℕ}
    (hm : formalLogOnePlusProductArgumentBasicFactor m) :
    m (1 : Fin 2) =
      (if m = Finsupp.single (1 : Fin 2) 1 then 1 else 0) +
        (if m =
            Finsupp.single (0 : Fin 2) 1 +
              Finsupp.single (1 : Fin 2) 1
          then 1 else 0) := by
  rcases hm with hleft | hright | hmixed
  · simp [hleft, finsupp_fin_two_single_left_ne_single_right]
  · simp [hright]
  · have hmixedRight :
        Finsupp.single (0 : Fin 2) 1 +
            Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (1 : Fin 2) 1 :=
      finsupp_fin_two_single_right_ne_mixed.symm
    simp [hmixed, hmixedRight]

theorem formalLogOnePlusProductArgumentBasicFactor_total_indicator
    {m : Fin 2 →₀ ℕ}
    (hm : formalLogOnePlusProductArgumentBasicFactor m) :
    (if m = Finsupp.single (0 : Fin 2) 1 then 1 else 0) +
          (if m = Finsupp.single (1 : Fin 2) 1 then 1 else 0) +
        (if m =
            Finsupp.single (0 : Fin 2) 1 +
              Finsupp.single (1 : Fin 2) 1
          then 1 else 0) =
      1 := by
  rcases hm with hleft | hright | hmixed
  · simp [hleft, finsupp_fin_two_single_left_ne_single_right]
  · have hrightLeft :
        Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (0 : Fin 2) 1 :=
      finsupp_fin_two_single_left_ne_single_right.symm
    simp [hright, hrightLeft]
  · have hmixedLeft :
        Finsupp.single (0 : Fin 2) 1 +
            Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (0 : Fin 2) 1 :=
      finsupp_fin_two_single_left_ne_mixed.symm
    have hmixedRight :
        Finsupp.single (0 : Fin 2) 1 +
            Finsupp.single (1 : Fin 2) 1 ≠
          Finsupp.single (1 : Fin 2) 1 :=
      finsupp_fin_two_single_right_ne_mixed.symm
    simp [hmixed, hmixedLeft, hmixedRight]

theorem formalLogOnePlusProductArgument_leftCoord_sum_eq_choiceCounts
    {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    (∑ i ∈ Finset.range q, l i (0 : Fin 2)) =
      formalLogOnePlusProductArgumentLeftChoiceCount q l +
        formalLogOnePlusProductArgumentMixedChoiceCount q l := by
  rw [formalLogOnePlusProductArgumentLeftChoiceCount,
    formalLogOnePlusProductArgumentMixedChoiceCount, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact formalLogOnePlusProductArgumentBasicFactor_left_coord (hbasic i hi)

theorem formalLogOnePlusProductArgument_rightCoord_sum_eq_choiceCounts
    {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    (∑ i ∈ Finset.range q, l i (1 : Fin 2)) =
      formalLogOnePlusProductArgumentRightChoiceCount q l +
        formalLogOnePlusProductArgumentMixedChoiceCount q l := by
  rw [formalLogOnePlusProductArgumentRightChoiceCount,
    formalLogOnePlusProductArgumentMixedChoiceCount, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact formalLogOnePlusProductArgumentBasicFactor_right_coord (hbasic i hi)

theorem formalLogOnePlusProductArgument_totalChoiceCount_eq
    {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentLeftChoiceCount q l +
        formalLogOnePlusProductArgumentRightChoiceCount q l +
      formalLogOnePlusProductArgumentMixedChoiceCount q l =
    q := by
  rw [formalLogOnePlusProductArgumentLeftChoiceCount,
    formalLogOnePlusProductArgumentRightChoiceCount,
    formalLogOnePlusProductArgumentMixedChoiceCount,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    (∑ i ∈ Finset.range q,
        (((if l i = Finsupp.single (0 : Fin 2) 1 then 1 else 0) +
            (if l i = Finsupp.single (1 : Fin 2) 1 then 1 else 0)) +
          (if l i =
              Finsupp.single (0 : Fin 2) 1 +
                Finsupp.single (1 : Fin 2) 1
          then 1 else 0))) =
        (∑ i ∈ Finset.range q, (1 : ℕ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact formalLogOnePlusProductArgumentBasicFactor_total_indicator
        (hbasic i hi)
    _ = q := by simp

theorem formalLogOnePlusProductArgument_choiceCounts_left_add_mixed_eq
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentLeftChoiceCount q l +
      formalLogOnePlusProductArgumentMixedChoiceCount q l =
        e (0 : Fin 2) := by
  rw [← formalLogOnePlusProductArgument_leftCoord_sum_eq_choiceCounts hbasic]
  have hsum := (Finset.mem_finsuppAntidiag.mp hl).1
  simpa [Finsupp.finsetSum_apply] using
    congrArg (fun m : Fin 2 →₀ ℕ => m (0 : Fin 2)) hsum

theorem formalLogOnePlusProductArgument_choiceCounts_right_add_mixed_eq
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentRightChoiceCount q l +
      formalLogOnePlusProductArgumentMixedChoiceCount q l =
        e (1 : Fin 2) := by
  rw [← formalLogOnePlusProductArgument_rightCoord_sum_eq_choiceCounts hbasic]
  have hsum := (Finset.mem_finsuppAntidiag.mp hl).1
  simpa [Finsupp.finsetSum_apply] using
    congrArg (fun m : Fin 2 →₀ ℕ => m (1 : Fin 2)) hsum

theorem formalLogOnePlusProductArgument_choiceCounts_system
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentLeftChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l =
        e (0 : Fin 2) ∧
      formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l =
        e (1 : Fin 2) ∧
      formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l =
        q := by
  exact
    ⟨formalLogOnePlusProductArgument_choiceCounts_left_add_mixed_eq
        hl hbasic,
      formalLogOnePlusProductArgument_choiceCounts_right_add_mixed_eq
        hl hbasic,
      formalLogOnePlusProductArgument_totalChoiceCount_eq hbasic⟩

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.CyclicValueGroup
section
noncomputable section

universe u x

open WithZero
open scoped NNReal Valued WithZero

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField

namespace WithZeroValuation

variable {R : Type u}
variable {Gamma : Type x} [LinearOrderedCommGroupWithZero Gamma]

noncomputable abbrev rankOne
    [Ring R]
    (v : Valuation R ℤᵐ⁰) [v.IsNontrivial] : v.RankOne where
  hom' :=
    (WithZeroMulInt.toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0)).comp
      MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' :=
    (WithZeroMulInt.toNNReal_strictMono
      (by norm_num : (1 : ℝ≥0) < 2)).comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial :=
    Valuation.IsNontrivial.exists_val_nontrivial (v := v)

theorem isCyclic_mulArchimedean
    (G : Type*) [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [IsCyclic G] :
    MulArchimedean G := by
  classical
  by_cases hsub : Subsingleton G
  · refine ⟨fun _ y hy => ?_⟩
    exact (hy.ne' (Subsingleton.elim y 1)).elim
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
  let a : G := LinearOrderedCommGroup.Subgroup.genLTOne (⊤ : Subgroup G)
  let b : G := a⁻¹
  have hb : 1 < b := by
    have ha : a < 1 := by
      simpa [a] using
      LinearOrderedCommGroup.Subgroup.genLTOne_lt_one (⊤ : Subgroup G)
    simpa [b] using (one_lt_inv'.2 ha)
  have hbtop : Subgroup.zpowers b = (⊤ : Subgroup G) := by
    have hatop : Subgroup.zpowers a = (⊤ : Subgroup G) := by
      simp [a]
    simpa [b, Subgroup.zpowers_inv] using hatop
  refine ⟨fun x y hy => ?_⟩
  have hxmem : x ∈ Subgroup.zpowers b := by
    rw [hbtop]
    trivial
  have hymem : y ∈ Subgroup.zpowers b := by
    rw [hbtop]
    trivial
  rw [Subgroup.mem_zpowers_iff] at hxmem hymem
  rcases hxmem with ⟨m, rfl⟩
  rcases hymem with ⟨l, hy_eq⟩
  rw [← hy_eq] at hy
  have hlpos : 0 < l :=
    (zpow_lt_zpow_iff_right hb).1 (by simpa using hy)
  obtain ⟨n, hn⟩ := Archimedean.arch m hlpos
  refine ⟨n, ?_⟩
  rw [← hy_eq]
  have hmn : m ≤ l * (n : ℤ) := by
    simpa [nsmul_eq_mul, mul_comm] using hn
  calc
    b ^ m ≤ b ^ (l * (n : ℤ)) :=
      (zpow_le_zpow_iff_right hb).2 hmn
    _ = (b ^ l) ^ n := by
      rw [zpow_mul, zpow_natCast]

theorem units_isCyclic_mulArchimedean
    (Gamma : Type x) [LinearOrderedCommGroupWithZero Gamma]
    [IsCyclic Gammaˣ] :
    MulArchimedean Gamma := by
  have : MulArchimedean Gammaˣ :=
    isCyclic_mulArchimedean Gammaˣ
  exact (Units.mulArchimedean_iff (G₀ := Gamma)).1 inferInstance

noncomputable abbrev rankOneOfUnitsIsCyclic
    [Ring R]
    (v : Valuation R Gamma) [v.IsNontrivial] [IsCyclic Gammaˣ] :
    v.RankOne := by
  haveI : MulArchimedean Gamma :=
    units_isCyclic_mulArchimedean Gamma
  haveI :
      MulArchimedean
        v.ValueGroup₀ :=
    MulArchimedean.comap
      (MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (v : R →*₀ Gamma))).toMonoidHom
      (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
        (f := (v : R →*₀ Gamma)))
  exact
    Classical.choice
      ((Valuation.nonempty_rankOne_iff_mulArchimedean
        (v := v)).2 inferInstance)

open LinearOrderedCommGroup

theorem isUniformizer_of_valuation_eq_exp_neg_one
    {K : Type u} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [v.IsRankOneDiscrete] (π : K)
    (hπ : v π = WithZero.exp (-1 : ℤ)) :
    v.IsUniformizer π := by
  rw [Valuation.IsUniformizer.iff, hπ]
  simpa using
    (congrArg Units.val
      (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
        (v := v) ⟨π, hπ⟩)).symm

theorem exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
    {K : Type u} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (hv : Function.Surjective v) :
    ∃ π : v.valuationSubring,
      v (π : K) = WithZero.exp (-1 : ℤ) := by
  rcases hv (WithZero.exp (-1 : ℤ)) with ⟨π, hπ⟩
  have hπmem : π ∈ v.valuationSubring := by
    change v π ≤ 1
    rw [hπ]
    change WithZero.exp (-1 : ℤ) ≤ WithZero.exp (0 : ℤ)
    rw [WithZero.exp_le_exp]
    norm_num
  exact ⟨⟨π, hπmem⟩, hπ⟩

end WithZeroValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCoreBase.ExplicitChoiceCounts
section
noncomputable section

noncomputable local instance instanceExplicitChoiceCounts1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

theorem formalLogOnePlusProductArgument_choiceCounts_total_add_mixed_eq_coord_sum
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    q + formalLogOnePlusProductArgumentMixedChoiceCount q l =
      e (0 : Fin 2) + e (1 : Fin 2) := by
  rcases formalLogOnePlusProductArgument_choiceCounts_system
      hl hbasic with ⟨hleft, hright, htotal⟩
  calc
    q + formalLogOnePlusProductArgumentMixedChoiceCount q l =
        (formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
            formalLogOnePlusProductArgumentMixedChoiceCount q l := by
      exact (congrArg
        (fun t : ℕ => t + formalLogOnePlusProductArgumentMixedChoiceCount q l)
        htotal).symm
    _ =
        (formalLogOnePlusProductArgumentLeftChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
        (formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) := by
      simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    _ = e (0 : Fin 2) + e (1 : Fin 2) := by
      rw [hleft, hright]

theorem formalLogOnePlusProductArgument_choiceCounts_q_le_coord_sum
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    q ≤ e (0 : Fin 2) + e (1 : Fin 2) := by
  have hsum :=
    formalLogOnePlusProductArgument_choiceCounts_total_add_mixed_eq_coord_sum
      hl hbasic
  exact Nat.le.intro hsum

theorem formalLogOnePlusProductArgument_mixedChoiceCount_eq_coord_sum_sub_q
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentMixedChoiceCount q l =
      e (0 : Fin 2) + e (1 : Fin 2) - q := by
  have hsum :=
    formalLogOnePlusProductArgument_choiceCounts_total_add_mixed_eq_coord_sum
      hl hbasic
  calc
    formalLogOnePlusProductArgumentMixedChoiceCount q l =
        q + formalLogOnePlusProductArgumentMixedChoiceCount q l - q := by
      rw [Nat.add_sub_cancel_left]
    _ = e (0 : Fin 2) + e (1 : Fin 2) - q := by
      rw [hsum]

theorem formalLogOnePlusProductArgument_leftChoiceCount_eq_q_sub_right_coord
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentLeftChoiceCount q l =
      q - e (1 : Fin 2) := by
  rcases formalLogOnePlusProductArgument_choiceCounts_system
      hl hbasic with ⟨_hleft, hright, htotal⟩
  have hq :
      e (1 : Fin 2) +
          formalLogOnePlusProductArgumentLeftChoiceCount q l =
        q := by
    calc
      e (1 : Fin 2) +
          formalLogOnePlusProductArgumentLeftChoiceCount q l =
        (formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
            formalLogOnePlusProductArgumentLeftChoiceCount q l := by
        rw [hright]
      _ =
        formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l := by
        simp only [Nat.add_left_comm, Nat.add_comm]
      _ = q := htotal
  calc
    formalLogOnePlusProductArgumentLeftChoiceCount q l =
        e (1 : Fin 2) +
            formalLogOnePlusProductArgumentLeftChoiceCount q l -
          e (1 : Fin 2) := by
      rw [Nat.add_sub_cancel_left]
    _ = q - e (1 : Fin 2) := by
      rw [hq]

theorem formalLogOnePlusProductArgument_rightChoiceCount_eq_q_sub_left_coord
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentRightChoiceCount q l =
      q - e (0 : Fin 2) := by
  rcases formalLogOnePlusProductArgument_choiceCounts_system
      hl hbasic with ⟨hleft, _hright, htotal⟩
  have hq :
      e (0 : Fin 2) +
          formalLogOnePlusProductArgumentRightChoiceCount q l =
        q := by
    calc
      e (0 : Fin 2) +
          formalLogOnePlusProductArgumentRightChoiceCount q l =
        (formalLogOnePlusProductArgumentLeftChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
            formalLogOnePlusProductArgumentRightChoiceCount q l := by
        rw [hleft]
      _ =
        formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l := by
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ = q := htotal
  calc
    formalLogOnePlusProductArgumentRightChoiceCount q l =
        e (0 : Fin 2) +
            formalLogOnePlusProductArgumentRightChoiceCount q l -
          e (0 : Fin 2) := by
      rw [Nat.add_sub_cancel_left]
    _ = q - e (0 : Fin 2) := by
      rw [hq]

theorem formalLogOnePlusProductArgument_choiceCounts_explicit
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentLeftChoiceCount q l =
          q - e (1 : Fin 2) ∧
      formalLogOnePlusProductArgumentRightChoiceCount q l =
          q - e (0 : Fin 2) ∧
        formalLogOnePlusProductArgumentMixedChoiceCount q l =
          e (0 : Fin 2) + e (1 : Fin 2) - q := by
  exact
    ⟨formalLogOnePlusProductArgument_leftChoiceCount_eq_q_sub_right_coord
        hl hbasic,
      formalLogOnePlusProductArgument_rightChoiceCount_eq_q_sub_left_coord
        hl hbasic,
      formalLogOnePlusProductArgument_mixedChoiceCount_eq_coord_sum_sub_q
        hl hbasic⟩

theorem formalLogOnePlusProductArgument_labelCounts_explicit
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 =
          q - e (1 : Fin 2) ∧
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 =
          q - e (0 : Fin 2) ∧
        formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 =
          e (0 : Fin 2) + e (1 : Fin 2) - q := by
  rcases formalLogOnePlusProductArgument_choiceCounts_explicit
      hl hbasic with ⟨hleft, hright, hmixed⟩
  exact
    ⟨by
      rw [← formalLogOnePlusProductArgument_leftChoiceCount_eq_labelCount_zero]
      exact hleft,
    by
      rw [← formalLogOnePlusProductArgument_rightChoiceCount_eq_labelCount_one]
      exact hright,
    by
      rw [←
        formalLogOnePlusProductArgument_mixedChoiceCount_eq_labelCount_two
          hbasic]
      exact hmixed⟩

theorem formalLogOnePlusProductArgumentBasicFactorChoices_labelCounts_explicit
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ formalLogOnePlusProductArgumentBasicFactorChoices q e) :
    formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 =
          q - e (1 : Fin 2) ∧
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 =
          q - e (0 : Fin 2) ∧
        formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 =
          e (0 : Fin 2) + e (1 : Fin 2) - q := by
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  exact formalLogOnePlusProductArgument_labelCounts_explicit hl.1 hl.2

theorem formalLogOnePlusProductArgumentBasicFactorChoices_subset_labelCountChoices
    (q : ℕ) (e : Fin 2 →₀ ℕ) :
    formalLogOnePlusProductArgumentBasicFactorChoices q e ⊆
      formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e := by
  intro l hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices]
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  have hprod :
      l ∈ formalLogOnePlusProductArgumentBasicFactorProductChoices q := by
    rw [mem_formalLogOnePlusProductArgumentBasicFactorProductChoices]
    exact ⟨(Finset.mem_finsuppAntidiag.mp hl.1).2, hl.2⟩
  exact
    ⟨hprod,
      formalLogOnePlusProductArgument_labelCounts_explicit hl.1 hl.2⟩

theorem formalLogOnePlusProductArgumentBasicFactorChoices_card_le_labelCountChoices
    (q : ℕ) (e : Fin 2 →₀ ℕ) :
    (formalLogOnePlusProductArgumentBasicFactorChoices q e).card ≤
      (formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e).card :=
  Finset.card_le_card
    (formalLogOnePlusProductArgumentBasicFactorChoices_subset_labelCountChoices
      q e)

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCoreBase.ChoicePositions
section
noncomputable section

noncomputable local instance instanceChoicePositions1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

noncomputable def formalLogOnePlusProductArgumentBasicFactorLeft :
    Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) 1

noncomputable def formalLogOnePlusProductArgumentBasicFactorRight :
    Fin 2 →₀ ℕ :=
  Finsupp.single (1 : Fin 2) 1

noncomputable def formalLogOnePlusProductArgumentBasicFactorMixed :
    Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1

theorem formalLogOnePlusProductArgumentBasicFactorLabel_eq_two_iff_of_basic
    {m : Fin 2 →₀ ℕ}
    (hm : formalLogOnePlusProductArgumentBasicFactor m) :
    formalLogOnePlusProductArgumentBasicFactorLabel m = (2 : Fin 3) ↔
      m = formalLogOnePlusProductArgumentBasicFactorMixed := by
  constructor
  · intro h
    rcases hm with hleft | hright | hmixed
    · simp [hleft] at h
    · simp [hright] at h
    · simpa [formalLogOnePlusProductArgumentBasicFactorMixed] using hmixed
  · intro h
    simp [h, formalLogOnePlusProductArgumentBasicFactorMixed]

noncomputable def formalLogOnePlusProductArgumentChoiceFromMixedLeft
    (q : ℕ) (M L : Finset ℕ) : ℕ →₀ (Fin 2 →₀ ℕ) :=
  Finsupp.onFinset (Finset.range q)
    (fun i =>
      if i ∈ Finset.range q then
        if i ∈ M then formalLogOnePlusProductArgumentBasicFactorMixed
        else if i ∈ L then formalLogOnePlusProductArgumentBasicFactorLeft
        else formalLogOnePlusProductArgumentBasicFactorRight
      else 0)
    (by
      intro i hi
      by_cases hq : i ∈ Finset.range q
      · exact hq
      · simp [hq] at hi)

@[simp] theorem formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem
    {q : ℕ} {M L : Finset ℕ} {i : ℕ} (hi : i ∈ Finset.range q) :
    formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i =
      if i ∈ M then formalLogOnePlusProductArgumentBasicFactorMixed
      else if i ∈ L then formalLogOnePlusProductArgumentBasicFactorLeft
      else formalLogOnePlusProductArgumentBasicFactorRight := by
  have hlt : i < q := Finset.mem_range.mp hi
  simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft, hlt]

@[simp] theorem formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_not_mem
    {q : ℕ} {M L : Finset ℕ} {i : ℕ} (hi : i ∉ Finset.range q) :
    formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i = 0 := by
  have hle : q ≤ i := by simpa [Finset.mem_range] using hi
  simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft, hle]

noncomputable def formalLogOnePlusProductArgumentMixedPositions
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : Finset ℕ :=
  (Finset.range q).filter fun i =>
    formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (2 : Fin 3)

noncomputable def formalLogOnePlusProductArgumentLeftPositions
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : Finset ℕ :=
  (Finset.range q).filter fun i =>
    formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (0 : Fin 3)

noncomputable def formalLogOnePlusProductArgumentRightPositions
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) : Finset ℕ :=
  (Finset.range q).filter fun i =>
    formalLogOnePlusProductArgumentBasicFactorLabel (l i) = (1 : Fin 3)

theorem formalLogOnePlusProductArgumentMixedPositions_card
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) :
    (formalLogOnePlusProductArgumentMixedPositions q l).card =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 2 := by
  simp [formalLogOnePlusProductArgumentMixedPositions,
    formalLogOnePlusProductArgumentBasicFactorLabelCount, Finset.sum_boole]

theorem formalLogOnePlusProductArgumentLeftPositions_card
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) :
    (formalLogOnePlusProductArgumentLeftPositions q l).card =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 0 := by
  simp [formalLogOnePlusProductArgumentLeftPositions,
    formalLogOnePlusProductArgumentBasicFactorLabelCount, Finset.sum_boole]

theorem formalLogOnePlusProductArgumentRightPositions_card
    (q : ℕ) (l : ℕ →₀ (Fin 2 →₀ ℕ)) :
    (formalLogOnePlusProductArgumentRightPositions q l).card =
      formalLogOnePlusProductArgumentBasicFactorLabelCount q l 1 := by
  simp [formalLogOnePlusProductArgumentRightPositions,
    formalLogOnePlusProductArgumentBasicFactorLabelCount, Finset.sum_boole]

theorem formalLogOnePlusProductArgumentMixedPositions_choiceFromMixedLeft
    {q : ℕ} {M L : Finset ℕ} (hM : M ⊆ Finset.range q) :
    formalLogOnePlusProductArgumentMixedPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = M := by
  ext i
  constructor
  · intro hi
    have hq : i ∈ Finset.range q := (Finset.mem_filter.mp hi).1
    have hlabel :
        formalLogOnePlusProductArgumentBasicFactorLabel
            (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i) =
          (2 : Fin 3) :=
      (Finset.mem_filter.mp hi).2
    by_cases hMi : i ∈ M
    · exact hMi
    · by_cases hLi : i ∈ L
      · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
          hMi, hLi, formalLogOnePlusProductArgumentBasicFactorLeft] at hlabel
      · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
          hMi, hLi, formalLogOnePlusProductArgumentBasicFactorRight] at hlabel
  · intro hMi
    have hq : i ∈ Finset.range q := hM hMi
    simp [formalLogOnePlusProductArgumentMixedPositions, hq, hMi,
      formalLogOnePlusProductArgumentBasicFactorMixed]

theorem formalLogOnePlusProductArgumentLeftPositions_choiceFromMixedLeft
    {q : ℕ} {M L : Finset ℕ} (hL : L ⊆ Finset.range q \ M) :
    formalLogOnePlusProductArgumentLeftPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) = L := by
  ext i
  constructor
  · intro hi
    have hq : i ∈ Finset.range q := (Finset.mem_filter.mp hi).1
    have hlabel :
        formalLogOnePlusProductArgumentBasicFactorLabel
            (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i) =
          (0 : Fin 3) :=
      (Finset.mem_filter.mp hi).2
    by_cases hMi : i ∈ M
    · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
        hMi, formalLogOnePlusProductArgumentBasicFactorMixed] at hlabel
    · by_cases hLi : i ∈ L
      · exact hLi
      · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
          hMi, hLi, formalLogOnePlusProductArgumentBasicFactorRight] at hlabel
  · intro hLi
    have hq : i ∈ Finset.range q := (Finset.mem_sdiff.mp (hL hLi)).1
    have hMi : i ∉ M := (Finset.mem_sdiff.mp (hL hLi)).2
    simp [formalLogOnePlusProductArgumentLeftPositions, hq, hMi, hLi,
      formalLogOnePlusProductArgumentBasicFactorLeft]

theorem formalLogOnePlusProductArgumentRightPositions_choiceFromMixedLeft
    {q : ℕ} {M L : Finset ℕ} (hL : L ⊆ Finset.range q \ M) :
    formalLogOnePlusProductArgumentRightPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L) =
      Finset.range q \ (M ∪ L) := by
  ext i
  constructor
  · intro hi
    rw [Finset.mem_sdiff]
    have hq : i ∈ Finset.range q := (Finset.mem_filter.mp hi).1
    have hlabel :
        formalLogOnePlusProductArgumentBasicFactorLabel
            (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L i) =
          (1 : Fin 3) :=
      (Finset.mem_filter.mp hi).2
    refine ⟨hq, ?_⟩
    rw [Finset.mem_union]
    intro hML
    rcases hML with hMi | hLi
    · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
        hMi, formalLogOnePlusProductArgumentBasicFactorMixed] at hlabel
    · have hMi : i ∉ M := (Finset.mem_sdiff.mp (hL hLi)).2
      simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hq,
        hMi, hLi, formalLogOnePlusProductArgumentBasicFactorLeft] at hlabel
  · intro hi
    rw [Finset.mem_sdiff] at hi
    rcases hi with ⟨hq, hnot⟩
    have hMi : i ∉ M := by
      intro h
      exact hnot (Finset.mem_union_left L h)
    have hLi : i ∉ L := by
      intro h
      exact hnot (Finset.mem_union_right M h)
    simp [formalLogOnePlusProductArgumentRightPositions, hq, hMi, hLi,
      formalLogOnePlusProductArgumentBasicFactorRight]

theorem formalLogOnePlusProductArgumentRightPositions_choiceFromMixedLeft_card
    {q a b : ℕ} {M L : Finset ℕ}
    (hMsub : M ⊆ Finset.range q) (hMcard : M.card = a + b - q)
    (hLsub : L ⊆ Finset.range q \ M) (hLcard : L.card = q - b)
    (hleft : a ≤ q) (hright : b ≤ q) (hsum : q ≤ a + b) :
    (formalLogOnePlusProductArgumentRightPositions q
      (formalLogOnePlusProductArgumentChoiceFromMixedLeft q M L)).card =
        q - a := by
  rw [formalLogOnePlusProductArgumentRightPositions_choiceFromMixedLeft hLsub]
  have hLrange : L ⊆ Finset.range q := fun i hi =>
    (Finset.mem_sdiff.mp (hLsub hi)).1
  have hdisj : Disjoint M L := by
    rw [Finset.disjoint_left]
    intro i hMi hLi
    exact (Finset.mem_sdiff.mp (hLsub hLi)).2 hMi
  have hunionSub : M ∪ L ⊆ Finset.range q := by
    intro i hi
    rcases Finset.mem_union.mp hi with hMi | hLi
    · exact hMsub hMi
    · exact hLrange hLi
  rw [Finset.card_sdiff_of_subset hunionSub, Finset.card_range]
  rw [Finset.card_union_of_disjoint hdisj, hMcard, hLcard]
  omega

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- GaloisCohomology.ProfiniteIntegers.CyclotomicTorsionQuotient
section
open scoped Topology

noncomputable section

namespace ClassFormation

instance : IsAddTorsionFree ZHat :=
  ⟨fun {_} hn {_ _} _ hab => zHatMulNat_injective (Nat.pos_of_ne_zero hn) hab⟩

instance : IsMulTorsionFree (Multiplicative ZHat) :=
  inferInstance

theorem topologicalClosure_torsion_zHatMul_prod
    (T : Type*) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
    (hT : Dense (CommGroup.torsion T : Set T)) :
    (CommGroup.torsion (Multiplicative ZHat × T)).topologicalClosure =
      (⊥ : Subgroup (Multiplicative ZHat)).prod (⊤ : Subgroup T) := by
  rw [CommGroup.torsion_prod,
    (CommGroup.isMulTorsionFree_iff_torsion_eq_bot.mp inferInstance)]
  apply SetLike.ext'
  rw [Subgroup.topologicalClosure_coe, Subgroup.coe_prod,
    closure_prod_eq]
  simp only [Subgroup.coe_bot, hT.closure_eq]
  rw [closure_singleton]
  ext x
  simp [Subgroup.mem_prod]

noncomputable def torsionQuotientZHatMulProdEquiv
    (T : Type*) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]
    (hT : Dense (CommGroup.torsion T : Set T)) :
    (Multiplicative ZHat × T) ⧸
        (CommGroup.torsion (Multiplicative ZHat × T)).topologicalClosure ≃*
      Multiplicative ZHat := by
  rw [topologicalClosure_torsion_zHatMul_prod T hT]
  let fstHom : Multiplicative ZHat × T →* Multiplicative ZHat :=
    MonoidHom.fst _ _
  have hker :
      fstHom.ker =
        (⊥ : Subgroup (Multiplicative ZHat)).prod (⊤ : Subgroup T) := by
    ext x
    simp [fstHom, Subgroup.mem_prod]
  rw [← hker]
  exact QuotientGroup.quotientKerEquivOfSurjective
    fstHom Prod.fst_surjective

end ClassFormation
end
end

