import Mathlib

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.NumberTheory.PiExponent.Polynomials.PolynomialLocalResidueResolution
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution
section LocalCoefficientField
variable {K R ι : Type*} [Field K] [CommRing R] [IsLocalRing R] [Algebra K R]
def residueAlgHom : R →ₐ[K] IsLocalRing.ResidueField R :=
  { IsLocalRing.residue R with commutes' := fun _ => rfl }
theorem isUnit_aeval_of_residue_independent (x : ι → R)
    (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i)))
    (f : MvPolynomial ι K) (hf : f ≠ 0) : IsUnit (MvPolynomial.aeval x f) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit (MvPolynomial.aeval x f)).mp
  intro hz
  apply hf
  apply hx.eq_zero_of_aeval_eq_zero
  have he := MvPolynomial.comp_aeval_apply (f := x) (residueAlgHom (K := K) (R := R)) f
  exact he.symm.trans hz
def rationalCoefficientMap (x : ι → R)
    (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i))) :
    FractionRing (MvPolynomial ι K) →+* R :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι K))
    (S := FractionRing (MvPolynomial ι K)) (g := (MvPolynomial.aeval x).toRingHom)
    (fun f => isUnit_aeval_of_residue_independent x hx f (nonZeroDivisors.coe_ne_zero f))
@[simp] theorem rationalCoefficientMap_polynomial (x : ι → R)
    (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i)))
    (f : MvPolynomial ι K) :
    rationalCoefficientMap x hx
      (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) f) =
        MvPolynomial.aeval x f :=
  IsLocalization.lift_eq _ _
theorem rationalCoefficientMap_injective (x : ι → R)
    (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i))) :
    Function.Injective (rationalCoefficientMap x hx) :=
  (rationalCoefficientMap x hx).injective
theorem residue_rationalCoefficientMap_injective (x : ι → R)
    (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i))) :
    Function.Injective ((IsLocalRing.residue R).comp (rationalCoefficientMap x hx)) :=
  ((IsLocalRing.residue R).comp (rationalCoefficientMap x hx)).injective
end LocalCoefficientField
variable (K : Type*) [Field K] (n : ℕ)
variable (Q : Ideal (MvPolynomial (Fin n) K)) [Q.IsPrime]
abbrev LocalPolynomialRing := Localization.AtPrime Q
abbrev LocalPolynomialResidue := Q.ResidueField
theorem actual_residue_field : LocalPolynomialResidue K n Q =
    IsLocalRing.ResidueField (LocalPolynomialRing K n Q) := rfl
def residueCoordinate (i : Fin n) : LocalPolynomialResidue K n Q :=
  algebraMap (MvPolynomial (Fin n) K) (LocalPolynomialResidue K n Q) (MvPolynomial.X i)
theorem localPolynomial_essFiniteType :
    Algebra.EssFiniteType K (LocalPolynomialRing K n Q) := by infer_instance
theorem localResidue_essFiniteType :
    Algebra.EssFiniteType K (LocalPolynomialResidue K n Q) := by
  exact Algebra.EssFiniteType.comp K (MvPolynomial (Fin n) K) _
theorem exists_separating_residue_basis [PerfectField K] :
    ∃ s : Finset (LocalPolynomialResidue K n Q),
      IsTranscendenceBasis K ((↑) : s → LocalPolynomialResidue K n Q) ∧
      Algebra.IsSeparable (IntermediateField.adjoin K (s : Set (LocalPolynomialResidue K n Q)))
        (LocalPolynomialResidue K n Q) := by
  let := localResidue_essFiniteType K n Q
  exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField K _
theorem exists_local_lifts (s : Finset (LocalPolynomialResidue K n Q)) :
    ∃ x : s → LocalPolynomialRing K n Q,
      ∀ i, IsLocalRing.residue (LocalPolynomialRing K n Q) (x i) = (i : LocalPolynomialResidue K n Q) := by
  classical
  choose x hx using fun i : s =>
    IsLocalRing.residue_surjective (R := LocalPolynomialRing K n Q) (i : LocalPolynomialResidue K n Q)
  exact ⟨x, hx⟩
theorem residue_coordinate_equations
    (s : Finset (LocalPolynomialResidue K n Q))
    [Algebra.IsSeparable
      (IntermediateField.adjoin K (s : Set (LocalPolynomialResidue K n Q)))
      (LocalPolynomialResidue K n Q)] (i : Fin n) :
    let F := IntermediateField.adjoin K (s : Set (LocalPolynomialResidue K n Q))
    let a := residueCoordinate K n Q i
    (minpoly F a).Monic ∧ Polynomial.aeval a (minpoly F a) = 0 ∧
      Polynomial.aeval a (Polynomial.derivative (minpoly F a)) ≠ 0 := by
  dsimp only
  refine ⟨minpoly.monic (Algebra.IsSeparable.isIntegral _ _), minpoly.aeval _ _, ?_⟩
  exact (Algebra.IsSeparable.isSeparable _ _).aeval_derivative_ne_zero (minpoly.aeval _ _)
end PiExponentJets.PolynomialLocalResidueResolution
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.CoordinateTranscendenceLocalization
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution
variable (K : Type*) [Field K] (n : ℕ)
variable (Q : Ideal (MvPolynomial (Fin n) K)) [Q.IsPrime]
lemma residueCoordinate_aeval (f : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (residueCoordinate K n Q) f =
      algebraMap (MvPolynomial (Fin n) K) (LocalPolynomialResidue K n Q) f := by
  have he : MvPolynomial.aeval (residueCoordinate K n Q) =
      IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (LocalPolynomialResidue K n Q) := by
    ext i
    simp only [MvPolynomial.aeval_X]
    rfl
  exact AlgHom.congr_fun he f
theorem residueCoordinate_adjoin_top :
    IntermediateField.adjoin K (Set.range (residueCoordinate K n Q)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨a, b, hb, hz⟩ :=
    IsFractionRing.div_surjective (MvPolynomial (Fin n) K ⧸ Q) z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply (IntermediateField.mem_adjoin_range_iff K (residueCoordinate K n Q) z).mpr
  refine ⟨f, g, ?_⟩
  simpa only [residueCoordinate_aeval,
    Ideal.algebraMap_quotient_residueField_mk] using hz.symm
theorem exists_coordinate_residue_basis :
    ∃ t : Set (LocalPolynomialResidue K n Q),
      t.Finite ∧ t ⊆ Set.range (residueCoordinate K n Q) ∧
      IsTranscendenceBasis K ((↑) : t → LocalPolynomialResidue K n Q) := by
  have htop := residueCoordinate_adjoin_top K n Q
  let : Algebra.IsAlgebraic
      (Algebra.adjoin K (Set.range (residueCoordinate K n Q)))
      (LocalPolynomialResidue K n Q) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, ht, htb⟩ :=
    exists_isTranscendenceBasis_subset (R := K) (Set.range (residueCoordinate K n Q))
  exact ⟨t, (Set.finite_range _).subset ht, ht, htb⟩
theorem exists_coordinate_basis_indices :
    ∃ (t : Set (LocalPolynomialResidue K n Q)) (j : t → Fin n),
      t.Finite ∧ Function.Injective j ∧
      (∀ a, residueCoordinate K n Q (j a) = (a : LocalPolynomialResidue K n Q)) ∧
      IsTranscendenceBasis K ((↑) : t → LocalPolynomialResidue K n Q) := by
  classical
  obtain ⟨t, hfin, ht, htb⟩ := exists_coordinate_residue_basis K n Q
  choose j hj using fun a : t => ht a.property
  refine ⟨t, j, hfin, ?_, hj, htb⟩
  intro a b hab
  apply Subtype.ext
  exact (hj a).symm.trans ((congrArg (residueCoordinate K n Q) hab).trans (hj b))
end PiExponentJets.PolynomialLocalResidueResolution
end
end OAI
end

-- OAI.NumberTheory.PiExponent.Polynomials.CoefficientLocalizationMaximal
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution
section MaximalKernel
variable {F A L : Type*} [Field F] [CommRing A] [Field L]
variable [Algebra F A] [Algebra F L] [Algebra.IsAlgebraic F L]
theorem algebraic_field_kernel_isMaximal (f : A →ₐ[F] L) :
    (RingHom.ker f.toRingHom).IsMaximal := by
  apply Ideal.Quotient.maximal_of_isField
  exact MulEquiv.isField (Subalgebra.isField_of_algebraic f.range)
    (Ideal.quotientKerEquivRange f).toRingEquiv.toMulEquiv
end MaximalKernel
variable {R A L : Type*} [CommRing R] [CommRing A] [CommRing L]
variable (M : Submonoid R) [Algebra R A] [IsLocalization M A]
include M in
theorem extended_kernel_eq (f : R →+* L) (g : A →+* L)
    (h : g.comp (algebraMap R A) = f) :
    (RingHom.ker f).map (algebraMap R A) = RingHom.ker g := by
  have hk : (RingHom.ker g).comap (algebraMap R A) = RingHom.ker f := by
    ext x
    change g (algebraMap R A x) = 0 ↔ f x = 0
    have he := RingHom.congr_fun h x
    change g (algebraMap R A x) = f x at he
    rw [he]
  rw [← hk]
  exact IsLocalization.map_under M A (RingHom.ker g)
end PiExponentJets.PolynomialLocalResidueResolution
end
end OAI
end

-- OAI.NumberTheory.PiExponent.Polynomials.RationalResidueCoefficientField
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.PolynomialLocalResidueResolution
open scoped IntermediateField.algebraAdjoinAdjoin
variable {K R ι : Type*} [Field K] [CommRing R] [IsLocalRing R] [Algebra K R]
variable (x : ι → R)
variable (hx : AlgebraicIndependent K (fun i => IsLocalRing.residue R (x i)))
def rationalResidueEquiv : FractionRing (MvPolynomial ι K) ≃ₐ[K]
    IntermediateField.adjoin K (Set.range (fun i => IsLocalRing.residue R (x i))) :=
  IsFractionRing.algEquivOfAlgEquiv hx.aevalEquiv
@[simp] theorem rationalResidueEquiv_polynomial (f : MvPolynomial ι K) :
    ((rationalResidueEquiv x hx
      (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) f)) :
        IsLocalRing.ResidueField R) =
      MvPolynomial.aeval (fun i => IsLocalRing.residue R (x i)) f := by
  rw [rationalResidueEquiv, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  rfl
def residueCoefficientSection :
    IntermediateField.adjoin K (Set.range (fun i => IsLocalRing.residue R (x i))) →+* R :=
  (rationalCoefficientMap x hx).comp (rationalResidueEquiv x hx).symm.toRingHom
theorem residueCoefficientSection_residue :
    (IsLocalRing.residue R).comp (residueCoefficientSection x hx) =
      (IntermediateField.adjoin K
        (Set.range (fun i => IsLocalRing.residue R (x i)))).val.toRingHom := by
  have h : (IsLocalRing.residue R).comp (rationalCoefficientMap x hx) =
      ((IntermediateField.adjoin K
        (Set.range (fun i => IsLocalRing.residue R (x i)))).val.toRingHom).comp
          (rationalResidueEquiv x hx).toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι K))
    apply RingHom.ext
    intro f
    change IsLocalRing.residue R
      (rationalCoefficientMap x hx (algebraMap _ (FractionRing (MvPolynomial ι K)) f)) =
      ((rationalResidueEquiv x hx (algebraMap _ (FractionRing (MvPolynomial ι K)) f)) :
        IsLocalRing.ResidueField R)
    rw [rationalCoefficientMap_polynomial, rationalResidueEquiv_polynomial]
    exact MvPolynomial.comp_aeval_apply (f := x) (residueAlgHom (K := K) (R := R)) f
  apply RingHom.ext
  intro a
  have ha := RingHom.congr_fun h ((rationalResidueEquiv x hx).symm a)
  change IsLocalRing.residue R
    (rationalCoefficientMap x hx ((rationalResidueEquiv x hx).symm a)) = (a : IsLocalRing.ResidueField R)
  change IsLocalRing.residue R
    (rationalCoefficientMap x hx ((rationalResidueEquiv x hx).symm a)) =
      ((rationalResidueEquiv x hx ((rationalResidueEquiv x hx).symm a)) :
        IsLocalRing.ResidueField R) at ha
  rw [AlgEquiv.apply_symm_apply] at ha
  exact ha
end PiExponentJets.PolynomialLocalResidueResolution
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.ParameterCombinations
noncomputable section
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators
variable {k σ ι : Type*} [CommRing k]
noncomputable def parameterCombination (s : Finset ι) (c : ι → k)
    (f : ι → MvPolynomial σ k) : MvPolynomial σ k :=
  ∑ i ∈ s, MvPolynomial.C (c i) * f i
theorem parameterCombination_totalDegree_le (s : Finset ι) (c : ι → k)
    (f : ι → MvPolynomial σ k) {d : ℕ}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (parameterCombination s c f).totalDegree ≤ d := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  calc
    (MvPolynomial.C (c i) * f i).totalDegree ≤
        (MvPolynomial.C (c i) : MvPolynomial σ k).totalDegree + (f i).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = (f i).totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
    _ ≤ d := hf i hi
theorem parameterCombination_mem (s : Finset ι) (c : ι → k)
    (f : ι → MvPolynomial σ k) (J : Ideal (MvPolynomial σ k))
    (hf : ∀ i ∈ s, f i ∈ J) : parameterCombination s c f ∈ J := by
  apply J.sum_mem
  intro i hi
  exact J.mul_mem_left _ (hf i hi)
theorem parameterCandidates_span_le {κ : Type*} (s : Finset ι) (c : κ → ι → k)
    (f : ι → MvPolynomial σ k) (J : Ideal (MvPolynomial σ k))
    (hf : ∀ i ∈ s, f i ∈ J) :
    Ideal.span (Set.range (fun j => parameterCombination s (c j) f)) ≤ J := by
  apply Ideal.span_le.mpr
  rintro p ⟨j, rfl⟩
  exact parameterCombination_mem s (c j) f J hf
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.FinsuppCandidates
noncomputable section
namespace OAI
namespace PiExponentJets.W22
variable {k σ ι : Type*} [CommRing k]
theorem linearCombination_eq_parameterCombination (f : ι → MvPolynomial σ k) (c : ι →₀ k) :
    Finsupp.linearCombination k f c = parameterCombination c.support c f := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, parameterCombination,
    MvPolynomial.C_mul']
theorem linearCombination_totalDegree_le (f : ι → MvPolynomial σ k) (c : ι →₀ k)
    {d : ℕ} (hf : ∀ i, (f i).totalDegree ≤ d) :
    (Finsupp.linearCombination k f c).totalDegree ≤ d := by
  rw [linearCombination_eq_parameterCombination]
  exact parameterCombination_totalDegree_le c.support c f (fun i _ => hf i)
theorem linearCombination_mem_ideal (f : ι → MvPolynomial σ k) (c : ι →₀ k)
    (J : Ideal (MvPolynomial σ k)) (hf : ∀ i, f i ∈ J) :
    Finsupp.linearCombination k f c ∈ J := by
  rw [linearCombination_eq_parameterCombination]
  exact parameterCombination_mem c.support c f J (fun i _ => hf i)
end PiExponentJets.W22
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.RegularSequenceHomZero
noncomputable section
namespace OAI
namespace PiExponentSiegelAux.W30
open Module
variable {R : Type*} [CommRing R]
theorem quotient_dual_eq_zero_of_regular (I : Ideal R) (r : R) (hrI : r ∈ I)
    (hr : IsSMulRegular R r) (φ : Dual R (R ⧸ I)) : φ = 0 := by
  apply LinearMap.ext
  intro x
  apply hr
  change r • φ x = r • (0 : R)
  rw [smul_zero, ← φ.map_smul]
  have hx : r • x = 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective I x
    change r • (Submodule.Quotient.mk a : R ⧸ I) = 0
    rw [← Submodule.Quotient.mk_smul I]
    apply (Submodule.Quotient.mk_eq_zero I).mpr
    simpa only [smul_eq_mul, mul_comm] using I.smul_mem a hrI
  rw [hx, map_zero]
theorem regularSequenceQuotient_dual_subsingleton (rs : List R)
    (hreg : RingTheory.Sequence.IsRegular R rs) (hne : rs ≠ []) :
    Subsingleton (Dual R (R ⧸ Ideal.ofList rs)) := by
  cases rs with
  | nil => exact (hne rfl).elim
  | cons r rs =>
    apply subsingleton_of_forall_eq 0
    intro φ
    apply quotient_dual_eq_zero_of_regular (Ideal.ofList (r :: rs)) r
    · exact Ideal.subset_span (by simp)
    · exact ((RingTheory.Sequence.isRegular_cons_iff R r rs).mp hreg).1
end PiExponentSiegelAux.W30
end OAI
end

-- OAI.Algebra.AlgebraicObstruction.SeriesJets
noncomputable section
namespace OAI
noncomputable section
open scoped BigOperators
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
variable {R σ ι : Type*} [CommRing R]
def Close (n : ℕ) (f g : ι → MvPowerSeries σ R) : Prop :=
  ∀ i e, e.degree < n → coeff e (f i) = coeff e (g i)
 theorem Close.refl (n : ℕ) (f : ι → MvPowerSeries σ R) : Close n f f :=
  fun _ _ _ => rfl
 theorem Close.symm {n : ℕ} {f g : ι → MvPowerSeries σ R} (h : Close n f g) :
    Close n g f := fun i e he => (h i e he).symm
 theorem Close.trans {n : ℕ} {f g h : ι → MvPowerSeries σ R}
    (hfg : Close n f g) (hgh : Close n g h) : Close n f h :=
  fun i e he => (hfg i e he).trans (hgh i e he)
 theorem Close.mono {n m : ℕ} {f g : ι → MvPowerSeries σ R}
    (h : Close n f g) (hm : m ≤ n) : Close m f g :=
  fun i e he => h i e (lt_of_lt_of_le he hm)
 theorem Close.zero (f g : ι → MvPowerSeries σ R) : Close 0 f g :=
  fun _ _ he => (Nat.not_lt_zero _ he).elim
 theorem Close.ext {f g : ι → MvPowerSeries σ R} (h : ∀ n, Close n f g) : f = g := by
  funext i
  ext e
  exact h (e.degree + 1) i e (Nat.lt_succ_self _)
variable (T : (ι → MvPowerSeries σ R) → (ι → MvPowerSeries σ R))
variable (hT : ∀ n f g, Close n f g → Close (n + 1) (T f) (T g))
include hT
 theorem iterate_step_close (n : ℕ) : Close n (T^[n] 0) (T^[n+1] 0) := by
  induction n with
  | zero => exact Close.zero _ _
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using hT n _ _ ih
 theorem iterate_later_close {n m : ℕ} (hnm : n ≤ m) :
    Close n (T^[n] 0) (T^[m] 0) := by
  induction m, hnm using Nat.le_induction with
  | base => exact Close.refl _ _
  | succ m hnm ih =>
    exact ih.trans ((iterate_step_close T hT m).mono hnm)
omit hT in
def fixedPoint : ι → MvPowerSeries σ R :=
  fun i e => coeff e ((T^[e.degree + 1] 0) i)
 theorem fixedPoint_close (n : ℕ) : Close n (fixedPoint T) (T^[n] 0) := by
  intro i e he
  exact iterate_later_close T hT (Nat.add_one_le_iff.mpr he) i e (Nat.lt_succ_self _)
 theorem fixedPoint_eq : T (fixedPoint T) = fixedPoint T := by
  apply Close.ext
  intro n
  apply (hT n _ _ (fixedPoint_close T hT n)).mono (Nat.le_succ n) |>.trans
  simpa only [Function.iterate_succ_apply'] using
    ((fixedPoint_close T hT (n+1)).symm.mono (Nat.le_succ n))
 theorem fixedPoint_unique {f : ι → MvPowerSeries σ R} (hf : T f = f) :
    f = fixedPoint T := by
  apply Close.ext
  intro n
  induction n with
  | zero => exact Close.zero _ _
  | succ n ih => simpa only [hf, fixedPoint_eq T hT] using hT n _ _ ih
 theorem exists_unique_fixedPoint : ∃! f, T f = f :=
  ⟨fixedPoint T, fixedPoint_eq T hT, fun _ h => fixedPoint_unique T hT h⟩
end BoundaryOnly.FormalObstruction.FormalCorrection
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
variable {R σ τ ι : Type*} [CommRing R]
def Vanishes (n : ℕ) (f : MvPowerSeries σ R) : Prop :=
  ∀ e, e.degree < n → coeff e f = 0
def Jet (n : ℕ) (f g : MvPowerSeries σ R) : Prop := Vanishes n (f-g)
 theorem Vanishes.iff_order {n : ℕ} {f : MvPowerSeries σ R} :
    Vanishes n f ↔ (n : ℕ∞) ≤ f.order := by
  constructor
  · exact nat_le_order
  · intro h e he
    exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) h)
 theorem Vanishes.zero (n : ℕ) : Vanishes n (0 : MvPowerSeries σ R) := by
  intro e he; exact map_zero _
 theorem Vanishes.mono {n m : ℕ} {f : MvPowerSeries σ R} (h : Vanishes n f)
    (hm : m ≤ n) : Vanishes m f := fun e he => h e (lt_of_lt_of_le he hm)
 theorem Vanishes.add {n : ℕ} {f g : MvPowerSeries σ R}
    (hf : Vanishes n f) (hg : Vanishes n g) : Vanishes n (f+g) := by
  intro e he; simp only [map_add, hf e he, hg e he, add_zero]
 theorem Vanishes.neg {n : ℕ} {f : MvPowerSeries σ R}
    (hf : Vanishes n f) : Vanishes n (-f) := by
  intro e he; simp only [map_neg, hf e he, neg_zero]
 theorem Vanishes.mul {n m : ℕ} {f g : MvPowerSeries σ R}
    (hf : Vanishes n f) (hg : Vanishes m g) : Vanishes (n+m) (f*g) := by
  apply Vanishes.iff_order.mpr
  calc
    ((n+m : ℕ) : ℕ∞) = (n : ℕ∞) + m := by simp only [Nat.cast_add]
    _ ≤ f.order + g.order := add_le_add (Vanishes.iff_order.mp hf) (Vanishes.iff_order.mp hg)
    _ ≤ (f*g).order := le_order_mul
 theorem Vanishes.all (f : MvPowerSeries σ R) : Vanishes 0 f :=
  fun _ h => (Nat.not_lt_zero _ h).elim
 theorem Vanishes.mul_right {n : ℕ} {f : MvPowerSeries σ R}
    (hf : Vanishes n f) (g : MvPowerSeries σ R) : Vanishes n (f*g) := by
  simpa only [Nat.add_zero] using hf.mul (Vanishes.all g)
 theorem Vanishes.mul_left {n : ℕ} {f : MvPowerSeries σ R}
    (hf : Vanishes n f) (g : MvPowerSeries σ R) : Vanishes n (g*f) := by
  simpa only [Nat.zero_add] using (Vanishes.all g).mul hf
 theorem Vanishes.sum {n : ℕ} (s : Finset ι) (f : ι → MvPowerSeries σ R)
    (hf : ∀ i ∈ s, Vanishes n (f i)) : Vanishes n (∑ i ∈ s, f i) := by
  classical
  intro e he
  simp only [map_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi e he
 theorem Vanishes.one_iff {f : MvPowerSeries σ R} :
    Vanishes 1 f ↔ constantCoeff f = 0 := by
  rw [Vanishes.iff_order]
  exact one_le_order_iff_constCoeff_eq_zero
 theorem Jet.iff_coeff {n : ℕ} {f g : MvPowerSeries σ R} :
    Jet n f g ↔ ∀ e, e.degree < n → coeff e f = coeff e g := by
  simp only [Jet, Vanishes, map_sub, sub_eq_zero]
 theorem Jet.refl (n : ℕ) (f : MvPowerSeries σ R) : Jet n f f :=
  Jet.iff_coeff.mpr fun _ _ => rfl
 theorem Jet.symm {n : ℕ} {f g : MvPowerSeries σ R} (h : Jet n f g) : Jet n g f :=
  Jet.iff_coeff.mpr fun e he => (Jet.iff_coeff.mp h e he).symm
 theorem Jet.trans {n : ℕ} {f g h : MvPowerSeries σ R}
    (hfg : Jet n f g) (hgh : Jet n g h) : Jet n f h :=
  Jet.iff_coeff.mpr fun e he => (Jet.iff_coeff.mp hfg e he).trans (Jet.iff_coeff.mp hgh e he)
 theorem Jet.mono {n m : ℕ} {f g : MvPowerSeries σ R} (h : Jet n f g)
    (hm : m ≤ n) : Jet m f g := Vanishes.mono h hm
 theorem Jet.neg {n : ℕ} {f g : MvPowerSeries σ R} (h : Jet n f g) : Jet n (-f) (-g) := by
  apply Jet.iff_coeff.mpr
  intro e he
  simp only [map_neg, Jet.iff_coeff.mp h e he]
 theorem Jet.sub {n : ℕ} {f g f' g' : MvPowerSeries σ R}
    (hf : Jet n f f') (hg : Jet n g g') : Jet n (f-g) (f'-g') := by
  apply Jet.iff_coeff.mpr
  intro e he
  simp only [map_sub, Jet.iff_coeff.mp hf e he, Jet.iff_coeff.mp hg e he]
 theorem jet_iff_truncTotal [Finite σ] {n : ℕ} {f g : MvPowerSeries σ R} :
    Jet n f g ↔ truncTotal n f = truncTotal n g := by
  rw [Jet.iff_coeff]
  constructor
  · intro h
    ext e
    by_cases he : e.degree < n
    · simpa only [coeff_truncTotal _ he] using h e he
    · simp only [coeff_truncTotal_eq_zero _ (not_lt.mp he)]
  · intro h e he
    simpa only [coeff_truncTotal _ he] using
      congrArg (fun polynomial : MvPolynomial σ R => polynomial.coeff e) h
 theorem Jet.subst [Finite σ] [Finite τ] {n : ℕ} {a b : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, Jet n (a i) (b i)) (f : MvPowerSeries σ R) :
    Jet n (MvPowerSeries.subst a f) (MvPowerSeries.subst b f) := by
  apply jet_iff_truncTotal.mpr
  have ha' := hasSubst_of_constantCoeff_zero ha
  have hb' := hasSubst_of_constantCoeff_zero hb
  have harg : (fun i => (truncTotal n (a i)).toMvPowerSeries) =
      (fun i => (truncTotal n (b i)).toMvPowerSeries) := by
    funext i
    exact congrArg MvPolynomial.toMvPowerSeries (jet_iff_truncTotal.mp (hab i))
  calc
    truncTotal n (MvPowerSeries.subst a f) = truncTotal n
      (MvPowerSeries.subst (fun i => (truncTotal n (a i)).toMvPowerSeries) f) :=
        truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le ha' (fun _ => le_refl n)
    _ = truncTotal n (MvPowerSeries.subst (fun i => (truncTotal n (b i)).toMvPowerSeries) f) :=
        congrArg (fun z => truncTotal n (MvPowerSeries.subst z f)) harg
    _ = truncTotal n (MvPowerSeries.subst b f) :=
        (truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le hb' (fun _ => le_refl n)).symm
end BoundaryOnly.FormalObstruction.FormalCorrection
end
end OAI
end

-- OAI.Algebra.AlgebraicObstruction.CorrectionOperator
noncomputable section
namespace OAI
noncomputable section
open scoped BigOperators
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
variable {R σ τ ι : Type*} [CommRing R]
 theorem Jet.sum {n : ℕ} (s : Finset ι) {f g : ι → MvPowerSeries σ R}
    (h : ∀ i ∈ s, Jet n (f i) (g i)) : Jet n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  apply Jet.iff_coeff.mpr
  intro e he
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i hi => Jet.iff_coeff.mp (h i hi) e he
 theorem positively_weighted_triple {n : ℕ} {f f' h h' g g' : MvPowerSeries σ R}
    (hf : Jet n f f') (hg : Jet n g g') (h0 : Vanishes 1 h) (h0' : Vanishes 1 h')
    (hh : Jet (n+1) h h') : Jet (n+1) (f*h*g) (f'*h'*g') := by
  change Vanishes (n+1) (f*h*g - f'*h'*g')
  have heq : f*h*g - f'*h'*g' =
      (f-f')*h*g + f'*(h-h')*g + f'*h'*(g-g') := by ring
  rw [heq]
  apply Vanishes.add
  · exact ((Vanishes.mul hf h0).mul_right g).add
      ((Vanishes.mul_left hh f').mul_right g)
  · simpa only [Nat.add_comm, mul_assoc] using (h0'.mul hg).mul_left f'
variable [Fintype ι]
def correctionArguments (x : τ → MvPowerSeries σ R) (v : ι → MvPowerSeries σ R)
    (B : Matrix ι ι (MvPowerSeries σ R)) : τ ⊕ ι → MvPowerSeries σ R
  | .inl t => x t
  | .inr i => ∑ j, B i j * v j
def remainderValue (H : Matrix ι ι (MvPowerSeries (τ ⊕ ι) R))
    (x : τ → MvPowerSeries σ R) (v : ι → MvPowerSeries σ R)
    (B : Matrix ι ι (MvPowerSeries σ R)) : Matrix ι ι (MvPowerSeries σ R) :=
  fun i j => subst (correctionArguments x v B) (H i j)
def correctionOperator (b : Matrix ι ι (MvPowerSeries σ R))
    (H : Matrix ι ι (MvPowerSeries (τ ⊕ ι) R))
    (x : τ → MvPowerSeries σ R) (v : ι → MvPowerSeries σ R)
    (B : Matrix ι ι (MvPowerSeries σ R)) : Matrix ι ι (MvPowerSeries σ R) :=
  -b - B.transpose * remainderValue H x v B * B
 theorem correctionArguments_centered (x : τ → MvPowerSeries σ R)
    (v : ι → MvPowerSeries σ R) (hx : ∀ t, constantCoeff (x t) = 0)
    (hv : ∀ i, Vanishes 2 (v i)) (B : Matrix ι ι (MvPowerSeries σ R)) :
    ∀ z, constantCoeff (correctionArguments x v B z) = 0 := by
  intro z
  cases z with
  | inl t => exact hx t
  | inr i =>
    apply Vanishes.one_iff.mp
    exact (Vanishes.sum Finset.univ (fun j => B i j * v j)
      (fun j _ => (hv j).mul_left (B i j))).mono (by omega)
 theorem correctionArguments_jet (x : τ → MvPowerSeries σ R)
    (v : ι → MvPowerSeries σ R) (hv : ∀ i, Vanishes 2 (v i))
    {n : ℕ} {B B' : Matrix ι ι (MvPowerSeries σ R)}
    (hB : ∀ i j, Jet n (B i j) (B' i j)) :
    ∀ z, Jet (n+2) (correctionArguments x v B z) (correctionArguments x v B' z) := by
  intro z
  cases z with
  | inl t => exact Jet.refl _ _
  | inr i =>
    apply Jet.sum
    intro j _
    change Vanishes (n+2) (B i j * v j - B' i j * v j)
    rw [← sub_mul]
    exact (hB i j).mul (hv j)
variable [Finite σ] [Finite τ]
omit [Finite σ] in
 theorem remainderValue_positive (H : Matrix ι ι (MvPowerSeries (τ ⊕ ι) R))
    (x : τ → MvPowerSeries σ R) (v : ι → MvPowerSeries σ R)
    (hH : ∀ i j, Vanishes 1 (H i j)) (hx : ∀ t, constantCoeff (x t) = 0)
    (hv : ∀ i, Vanishes 2 (v i)) (B : Matrix ι ι (MvPowerSeries σ R)) (i j : ι) :
    Vanishes 1 (remainderValue H x v B i j) := by
  apply Vanishes.one_iff.mpr
  have ha := correctionArguments_centered x v hx hv B
  exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha
    (Vanishes.one_iff.mp (hH i j))
 theorem remainderValue_jet (H : Matrix ι ι (MvPowerSeries (τ ⊕ ι) R))
    (x : τ → MvPowerSeries σ R) (v : ι → MvPowerSeries σ R)
    (hx : ∀ t, constantCoeff (x t) = 0) (hv : ∀ i, Vanishes 2 (v i))
    {n : ℕ} {B B' : Matrix ι ι (MvPowerSeries σ R)}
    (hB : ∀ i j, Jet n (B i j) (B' i j)) (i j : ι) :
    Jet (n+2) (remainderValue H x v B i j) (remainderValue H x v B' i j) := by
  exact Jet.subst (correctionArguments_centered x v hx hv B)
    (correctionArguments_centered x v hx hv B') (correctionArguments_jet x v hv hB) (H i j)
 theorem correctionOperator_contracts (b : Matrix ι ι (MvPowerSeries σ R))
    (H : Matrix ι ι (MvPowerSeries (τ ⊕ ι) R))
    (x : τ → MvPowerSeries σ R) (v : ι → MvPowerSeries σ R)
    (hH : ∀ i j, Vanishes 1 (H i j)) (hx : ∀ t, constantCoeff (x t) = 0)
    (hv : ∀ i, Vanishes 2 (v i))
    {n : ℕ} {B B' : Matrix ι ι (MvPowerSeries σ R)}
    (hB : ∀ i j, Jet n (B i j) (B' i j)) (i j : ι) :
    Jet (n+1) (correctionOperator b H x v B i j) (correctionOperator b H x v B' i j) := by
  classical
  simp only [correctionOperator, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  apply Jet.sub (Jet.refl _ _)
  apply Jet.sum
  intro l _
  apply Jet.sum
  intro k _
  exact positively_weighted_triple (hB k i) (hB l j)
    (remainderValue_positive H x v hH hx hv B k l)
    (remainderValue_positive H x v hH hx hv B' k l)
    ((remainderValue_jet H x v hx hv hB k l).mono (by omega))
theorem exists_correction_matrix (b : Matrix ι ι (MvPowerSeries σ R))
    (H : Matrix ι ι (MvPowerSeries (τ ⊕ ι) R))
    (x : τ → MvPowerSeries σ R) (v : ι → MvPowerSeries σ R)
    (hH : ∀ i j, Vanishes 1 (H i j)) (hx : ∀ t, constantCoeff (x t) = 0)
    (hv : ∀ i, Vanishes 2 (v i)) :
    ∃ B : Matrix ι ι (MvPowerSeries σ R), B = -b - B.transpose * remainderValue H x v B * B := by
  let T : ((ι × ι) → MvPowerSeries σ R) → ((ι × ι) → MvPowerSeries σ R) :=
    fun B ij => correctionOperator b H x v (fun i j => B (i,j)) ij.1 ij.2
  have hT : ∀ n f g, Close n f g → Close (n+1) (T f) (T g) := by
    intro n f g hfg ij e he
    exact Jet.iff_coeff.mp (correctionOperator_contracts b H x v hH hx hv
      (fun i j => Jet.iff_coeff.mpr (hfg (i,j))) ij.1 ij.2) e he
  refine ⟨fun i j => fixedPoint T (i,j), ?_⟩
  funext i j
  exact (congrFun (fixedPoint_eq T hT) (i,j)).symm
end BoundaryOnly.FormalObstruction.FormalCorrection
end
end OAI
end

-- OAI.Algebra.AlgebraicObstruction.Differentiation
noncomputable section
namespace OAI
noncomputable section
open scoped BigOperators
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
variable {R σ τ ι S : Type*} [CommRing R]
 theorem Jet.mul {n : ℕ} {f f' g g' : MvPowerSeries σ R}
    (hf : Jet n f f') (hg : Jet n g g') : Jet n (f*g) (f'*g') := by
  change Vanishes n (f*g-f'*g')
  have heq : f*g-f'*g' = (f-f')*g + f'*(g-g') := by ring
  rw [heq]
  exact (Vanishes.mul_right hf g).add (Vanishes.mul_left hg f')
 theorem Jet.pderiv {n : ℕ} {f g : MvPowerSeries σ R}
    (h : Jet (n+1) f g) (i : σ) : Jet n (MvPowerSeries.pderiv (R := R) i f) (MvPowerSeries.pderiv (R := R) i g) := by
  classical
  apply Jet.iff_coeff.mpr
  intro e he
  simp only [MvPowerSeries.coeff_pderiv]
  rw [Jet.iff_coeff.mp h (e + Finsupp.single i 1) (by
    simp only [map_add, Finsupp.degree_single]; omega)]
 theorem Vanishes.pderiv {n : ℕ} {f : MvPowerSeries σ R}
    (h : Vanishes (n+1) f) (i : σ) : Vanishes n (MvPowerSeries.pderiv (R := R) i f) := by
  have hf : Jet (n+1) f 0 := by simpa only [Jet, sub_zero] using h
  simpa only [Jet, map_zero, sub_zero] using hf.pderiv i
 theorem jet_trunc [Finite σ] (n : ℕ) (f : MvPowerSeries σ R) :
    Jet n f (truncTotal n f).toMvPowerSeries := by
  apply Jet.iff_coeff.mpr
  intro e he
  simp only [MvPolynomial.coeff_coe, coeff_truncTotal _ he]
 theorem Jet.subst_series [Finite σ] [Finite τ] {n : ℕ} {f g : MvPowerSeries σ R}
    (a : σ → MvPowerSeries τ R) (ha : ∀ i, constantCoeff (a i) = 0) (h : Jet n f g) :
    Jet n (MvPowerSeries.subst a f) (MvPowerSeries.subst a g) := by
  apply jet_iff_truncTotal.mpr
  have hh := jet_iff_truncTotal.mp h
  calc
    truncTotal n (MvPowerSeries.subst a f) = truncTotal n (MvPowerSeries.subst a (truncTotal n f).toMvPowerSeries) :=
      truncTotal_subst_eq_truncTotal_truncTotal_subst ha
    _ = truncTotal n (MvPowerSeries.subst a (truncTotal n g).toMvPowerSeries) := by rw [hh]
    _ = truncTotal n (MvPowerSeries.subst a g) := (truncTotal_subst_eq_truncTotal_truncTotal_subst ha).symm
 theorem Vanishes.subst [Finite σ] [Finite τ] {n : ℕ} {f : MvPowerSeries σ R}
    (hf : Vanishes n f) (a : σ → MvPowerSeries τ R) (ha : ∀ i, constantCoeff (a i) = 0) :
    Vanishes n (MvPowerSeries.subst a f) := by
  have h : Jet n f 0 := by simpa only [Jet,sub_zero] using hf
  have hh := Jet.subst_series a ha h
  simpa only [Jet, ← MvPowerSeries.substAlgHom_apply (hasSubst_of_constantCoeff_zero ha), map_zero, sub_zero] using hh
theorem derivation_aeval [Fintype σ] [CommRing S] [Algebra R S]
    (D : Derivation R S S) (a : σ → S) (p : MvPolynomial σ R) :
    D (MvPolynomial.aeval a p) =
      ∑ i, MvPolynomial.aeval a (MvPolynomial.pderiv i p) * D (a i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p t hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, MvPolynomial.aeval_X,
      MvPolynomial.pderiv_X, map_add, add_mul, Finset.sum_add_distrib, hp]
    simp [Pi.single_apply, Finset.mul_sum, mul_assoc]
 theorem pderiv_subst_polynomial [Fintype σ] (a : σ → MvPowerSeries τ R)
    (p : MvPolynomial σ R) (j : τ) :
    MvPowerSeries.pderiv (R := R) j (MvPowerSeries.subst a p.toMvPowerSeries) =
      ∑ i, subst a (MvPowerSeries.pderiv (R := R) i p.toMvPowerSeries) * MvPowerSeries.pderiv (R := R) j (a i) := by
  simp only [subst_coe, MvPowerSeries.pderiv_coe]
  exact derivation_aeval (MvPowerSeries.pderiv (R := R) j) a p
theorem pderiv_subst [Fintype σ] [Finite τ] (a : σ → MvPowerSeries τ R)
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) (j : τ) :
    MvPowerSeries.pderiv (R := R) j (MvPowerSeries.subst a f) =
      ∑ i, subst a (MvPowerSeries.pderiv (R := R) i f) * MvPowerSeries.pderiv (R := R) j (a i) := by
  classical
  ext e
  let p := truncTotal (e.degree+2) f
  have hfp : Jet (e.degree+2) f p.toMvPowerSeries := jet_trunc _ _
  have hleft : Jet (e.degree+1) (MvPowerSeries.pderiv (R := R) j (MvPowerSeries.subst a f))
      (MvPowerSeries.pderiv (R := R) j (MvPowerSeries.subst a p.toMvPowerSeries)) :=
    (Jet.subst_series a ha hfp).pderiv j
  have hright : Jet (e.degree+1)
      (∑ i, subst a (MvPowerSeries.pderiv (R := R) i f) * MvPowerSeries.pderiv (R := R) j (a i))
      (∑ i, subst a (MvPowerSeries.pderiv (R := R) i p.toMvPowerSeries) * MvPowerSeries.pderiv (R := R) j (a i)) := by
    apply Jet.iff_coeff.mpr
    intro exponent degree_lt
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro index _
    exact Jet.iff_coeff.mp
      ((Jet.subst_series a ha (hfp.pderiv index)).mul (Jet.refl _ _)) exponent degree_lt
  rw [Jet.iff_coeff.mp hleft e (Nat.lt_succ_self _), pderiv_subst_polynomial]
  exact (Jet.iff_coeff.mp hright e (Nat.lt_succ_self _)).symm
end BoundaryOnly.FormalObstruction.FormalCorrection
end
end OAI
end

-- OAI.Algebra.AlgebraicObstruction.TaylorRemainder
noncomputable section
namespace OAI
noncomputable section
open scoped BigOperators
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
open scoped Classical
variable {R σ κ : Type*} [CommRing R] [Fintype κ]
noncomputable def monomialFactor (m : κ → σ →₀ ℕ) (f : MvPowerSeries σ R)
    (j : κ) : MvPowerSeries σ R := fun e => by
  classical
  exact if h : ∃ k, m k ≤ e + m j then
    if j = h.choose then coeff (e + m j) f else 0 else 0
 theorem coeff_monomialFactor (m : κ → σ →₀ ℕ) (f : MvPowerSeries σ R)
    (j : κ) (e : σ →₀ ℕ) :
    coeff e (monomial (m j) 1 * monomialFactor m f j) =
      if h : ∃ k, m k ≤ e then if j = h.choose then coeff e f else 0 else 0 := by
  classical
  rw [coeff_monomial_mul]
  by_cases hj : m j ≤ e
  · rw [ite_eq_left hj]
    simp only [one_mul, monomialFactor, coeff_apply, tsub_add_cancel_of_le hj]
  · rw [ite_eq_right hj]
    split_ifs with h heq
    · exact (hj (heq ▸ h.choose_spec)).elim
    all_goals rfl
 theorem monomial_factorization (m : κ → σ →₀ ℕ) (f : MvPowerSeries σ R)
    (hzero : ∀ e, (¬ ∃ k, m k ≤ e) → coeff e f = 0) :
    f = ∑ j, monomial (m j) 1 * monomialFactor m f j := by
  classical
  ext e
  simp only [map_sum, coeff_monomialFactor]
  by_cases h : ∃ k, m k ≤ e
  · simp only [dite_eq_left h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [dite_eq_right h, Finset.sum_const_zero, hzero e h]
 theorem monomialFactor_vanishes (m : κ → σ →₀ ℕ) (f : MvPowerSeries σ R)
    {a b : ℕ} (hf : Vanishes (a+b) f) (hm : ∀ j, (m j).degree = b) (j : κ) :
    Vanishes a (monomialFactor m f j) := by
  classical
  intro e he
  change (if h : ∃ k, m k ≤ e + m j then
    if j = h.choose then coeff (e + m j) f else 0 else 0) = 0
  split_ifs
  · apply hf
    simp only [map_add, hm]
    omega
  all_goals rfl
end BoundaryOnly.FormalObstruction.FormalCorrection
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
variable {R σ τ ι : Type*} [CommRing R]
theorem constantCoeff_killCompl (e : σ ↪ τ) (f : MvPowerSeries τ R) :
    constantCoeff (killCompl e f) = constantCoeff f := by
  change coeff 0 (killCompl e f) = coeff 0 f
  rw [coeff_killCompl, Finsupp.embDomain_zero]
theorem Jet.killCompl {n : ℕ} {f g : MvPowerSeries τ R}
    (e : σ ↪ τ) (h : Jet n f g) : Jet n (killCompl e f) (killCompl e g) := by
  apply Jet.iff_coeff.mpr
  intro d hd
  simp only [coeff_killCompl]
  apply Jet.iff_coeff.mp h
  simpa only [Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain] using hd
theorem killCompl_subst [Finite σ] [Finite τ] [Finite ι]
    (e : σ ↪ τ) (a : ι → MvPowerSeries τ R)
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries ι R) :
    killCompl e (subst a f) = subst (fun i => killCompl e (a i)) f := by
  classical
  ext d
  have hb : ∀ i, constantCoeff (killCompl e (a i)) = 0 := by
    intro i; rw [constantCoeff_killCompl, ha]
  let p := truncTotal (d.degree+1) f
  have hp : Jet (d.degree+1) f p.toMvPowerSeries := jet_trunc _ _
  have hl := (Jet.subst_series a ha hp).killCompl e
  have hr := Jet.subst_series (fun i => killCompl e (a i)) hb hp
  rw [Jet.iff_coeff.mp hl d (Nat.lt_succ_self _),
      Jet.iff_coeff.mp hr d (Nat.lt_succ_self _)]
  simp only [subst_coe, MvPolynomial.comp_aeval_apply]
def dropExponent (e : (σ ⊕ τ) →₀ ℕ) : σ →₀ ℕ :=
  e.comapDomain Sum.inl Sum.inl_injective.injOn
theorem embed_dropExponent (e : (σ ⊕ τ) →₀ ℕ) (h : ∀ i, e (Sum.inr i) = 0) :
    Finsupp.embDomain (Function.Embedding.inl : σ ↪ σ ⊕ τ) (dropExponent e) = e := by
  classical
  ext i
  cases i with
  | inl i => exact Finsupp.embDomain_apply_self _ _ i
  | inr i => simp [h]
theorem coeff_eq_zero_of_killCompl (f : MvPowerSeries (σ ⊕ τ) R)
    (hf : killCompl (Function.Embedding.inl : σ ↪ σ ⊕ τ) f = 0)
    (e : (σ ⊕ τ) →₀ ℕ) (he : ∀ i, e (Sum.inr i) = 0) : coeff e f = 0 := by
  have h := congrArg (coeff (dropExponent e)) hf
  simpa only [coeff_killCompl, embed_dropExponent e he, map_zero] using h
theorem single_le_exponent (i : σ) (e : σ →₀ ℕ) (h : 1 ≤ e i) :
    Finsupp.single i 1 ≤ e := (Finsupp.single_le_iff).mpr h
theorem no_delta_coeff (f : MvPowerSeries (σ ⊕ τ) R)
    (hf : killCompl (Function.Embedding.inl : σ ↪ σ ⊕ τ) f = 0)
    (e : (σ ⊕ τ) →₀ ℕ)
    (he : ¬ ∃ i : τ, Finsupp.single (Sum.inr i) 1 ≤ e) : coeff e f = 0 := by
  apply coeff_eq_zero_of_killCompl f hf e
  intro i
  have hi : ¬ 1 ≤ e (Sum.inr i) := fun hi => he ⟨i, single_le_exponent _ _ hi⟩
  omega
theorem no_two_delta_coeff (f : MvPowerSeries (σ ⊕ τ) R)
    (hf : killCompl (Function.Embedding.inl : σ ↪ σ ⊕ τ) f = 0)
    (hd : ∀ i, killCompl (Function.Embedding.inl : σ ↪ σ ⊕ τ) (MvPowerSeries.pderiv (R := R) (Sum.inr i) f) = 0)
    (e : (σ ⊕ τ) →₀ ℕ)
    (he : ¬ ∃ ij : τ × τ, Finsupp.single (Sum.inr ij.1) 1 + Finsupp.single (Sum.inr ij.2) 1 ≤ e) :
    coeff e f = 0 := by
  classical
  by_cases hone : ∃ i : τ, Finsupp.single (Sum.inr i) 1 ≤ e
  · obtain ⟨i, hi⟩ := hone
    let e' := e - Finsupp.single (Sum.inr i) 1
    have heq : e' + Finsupp.single (Sum.inr i) 1 = e := tsub_add_cancel_of_le hi
    have hz : ∀ j, e' (Sum.inr j) = 0 := by
      intro j
      by_contra hj
      have hj' : Finsupp.single (Sum.inr j) 1 ≤ e' := single_le_exponent _ _ (by omega)
      apply he
      refine ⟨(j,i), ?_⟩
      rw [← heq]
      exact add_le_add hj' le_rfl
    have hcoeff := coeff_eq_zero_of_killCompl _ (hd i) e' hz
    simpa only [coeff_pderiv, hz, Nat.cast_zero, zero_add, mul_one, heq] using hcoeff
  · exact no_delta_coeff f hf e hone
end BoundaryOnly.FormalObstruction.FormalCorrection
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
open scoped Classical
variable {R α ι : Type*} [CommRing R]
abbrev Extended := (α ⊕ ι) ⊕ ι
def baseArguments : (α ⊕ ι) → MvPowerSeries (Extended (α := α) (ι := ι)) R :=
  fun i => X (Sum.inl i)
def shiftedArguments : (α ⊕ ι) → MvPowerSeries (Extended (α := α) (ι := ι)) R :=
  Sum.elim (fun a => X (Sum.inl (Sum.inl a)))
    (fun i => X (Sum.inl (Sum.inr i)) + X (Sum.inr i))
theorem baseArguments_centered [Fintype α] [Fintype ι] (i : α ⊕ ι) :
    constantCoeff (baseArguments (R := R) i) = 0 := by simp [baseArguments]
theorem shiftedArguments_centered [Fintype α] [Fintype ι] (i : α ⊕ ι) :
    constantCoeff (shiftedArguments (R := R) i) = 0 := by
  cases i <;> simp [shiftedArguments]
abbrev dropDelta : MvPowerSeries (Extended (α := α) (ι := ι)) R →ₐ[R] MvPowerSeries (α ⊕ ι) R :=
  killCompl (Function.Embedding.inl : (α ⊕ ι) ↪ (α ⊕ ι) ⊕ ι)
theorem dropDelta_baseArguments [Fintype α] [Fintype ι] (i : α ⊕ ι) :
    dropDelta (baseArguments (R := R) i) = X i := by
  exact killCompl_X i
theorem dropDelta_X [Fintype α] [Fintype ι] (i : ι) :
    dropDelta (X (Sum.inr i) : MvPowerSeries (Extended (α := α)) R) = 0 := by
  apply killCompl_X_eq_zero
  simp
variable [Fintype α] [Fintype ι]
theorem dropDelta_shiftedArguments (i : α ⊕ ι) :
    dropDelta (shiftedArguments (R := R) i) = X i := by
  cases i with
  | inl i => exact dropDelta_baseArguments (Sum.inl i)
  | inr i =>
    change dropDelta (baseArguments (Sum.inr i) + X (Sum.inr i)) = _
    rw [map_add, dropDelta_baseArguments, dropDelta_X, add_zero]
theorem dropDelta_subst_base (f : MvPowerSeries (α ⊕ ι) R) :
    dropDelta (subst baseArguments f) = f := by
  rw [killCompl_subst _ _ baseArguments_centered]
  simp only [dropDelta_baseArguments, subst_self, id_eq]
theorem dropDelta_subst_shifted (f : MvPowerSeries (α ⊕ ι) R) :
    dropDelta (subst shiftedArguments f) = f := by
  rw [killCompl_subst _ _ shiftedArguments_centered]
  simp only [dropDelta_shiftedArguments, subst_self, id_eq]
theorem pderiv_delta_subst_base (f : MvPowerSeries (α ⊕ ι) R) (i : ι) :
    MvPowerSeries.pderiv (R := R) (Sum.inr i) (subst baseArguments f) = 0 := by
  rw [pderiv_subst _ baseArguments_centered]
  simp [baseArguments]
theorem pderiv_delta_subst_shifted (f : MvPowerSeries (α ⊕ ι) R) (i : ι) :
    MvPowerSeries.pderiv (R := R) (Sum.inr i) (subst shiftedArguments f) =
      subst shiftedArguments (MvPowerSeries.pderiv (R := R) (Sum.inr i) f) := by
  rw [pderiv_subst _ shiftedArguments_centered, Fintype.sum_sum_type]
  simp [shiftedArguments, MvPowerSeries.pderiv_X, Pi.single_apply]
noncomputable def universalDifference (f : MvPowerSeries (α ⊕ ι) R) : MvPowerSeries (Extended (α := α) (ι := ι)) R :=
  subst shiftedArguments f - subst baseArguments f
noncomputable def universalRemainder (f : MvPowerSeries (α ⊕ ι) R) : MvPowerSeries (Extended (α := α) (ι := ι)) R :=
  universalDifference f - ∑ i : ι, X (Sum.inr i) * subst baseArguments (MvPowerSeries.pderiv (R := R) (Sum.inr i) f)
theorem dropDelta_difference (f : MvPowerSeries (α ⊕ ι) R) :
    dropDelta (universalDifference f) = 0 := by
  simp only [universalDifference, map_sub, dropDelta_subst_base, dropDelta_subst_shifted, sub_self]
theorem dropDelta_remainder (f : MvPowerSeries (α ⊕ ι) R) :
    dropDelta (universalRemainder f) = 0 := by
  simp only [universalRemainder, map_sub, dropDelta_difference, map_sum, map_mul,
    dropDelta_X, zero_mul, Finset.sum_const_zero, sub_zero]
theorem dropDelta_pderiv_remainder (f : MvPowerSeries (α ⊕ ι) R) (i : ι) :
    dropDelta (MvPowerSeries.pderiv (R := R) (Sum.inr i) (universalRemainder f)) = 0 := by
  simp [universalRemainder, universalDifference, map_sub, map_sum,
    Derivation.leibniz, smul_eq_mul, pderiv_delta_subst_base, pderiv_delta_subst_shifted,
    dropDelta_subst_shifted, dropDelta_subst_base, MvPowerSeries.pderiv_X, Pi.single_apply]
theorem universalDifference_vanishes {n : ℕ} (f : MvPowerSeries (α ⊕ ι) R) (hf : Vanishes n f) :
    Vanishes n (universalDifference f) := by
  simpa only [universalDifference, sub_eq_add_neg] using
    (hf.subst _ shiftedArguments_centered).add (hf.subst _ baseArguments_centered).neg
theorem universalRemainder_vanishes (f : MvPowerSeries (α ⊕ ι) R) (hf : Vanishes 3 f) :
    Vanishes 3 (universalRemainder f) := by
  unfold universalRemainder
  rw [sub_eq_add_neg]
  apply (universalDifference_vanishes f hf).add
  apply Vanishes.neg
  apply Vanishes.sum
  intro i _
  have hx : Vanishes 1 (X (Sum.inr i) : MvPowerSeries (Extended (α := α)) R) :=
    Vanishes.one_iff.mpr (by simp)
  exact hx.mul ((hf.pderiv (Sum.inr i)).subst _ baseArguments_centered)
theorem exists_taylor_remainder (f : MvPowerSeries (α ⊕ ι) R) (hf : Vanishes 3 f) :
    ∃ H : Matrix ι ι (MvPowerSeries (Extended (α := α)) R),
      (∀ i j, Vanishes 1 (H i j)) ∧
      subst shiftedArguments f = subst baseArguments f +
        (∑ i, X (Sum.inr i) * subst baseArguments (MvPowerSeries.pderiv (R := R) (Sum.inr i) f)) +
        ∑ i, ∑ j, X (Sum.inr i) * H i j * X (Sum.inr j) := by
  let m : (ι × ι) → (Extended (α := α)) →₀ ℕ :=
    fun ij => Finsupp.single (Sum.inr ij.1) 1 + Finsupp.single (Sum.inr ij.2) 1
  let H : Matrix ι ι (MvPowerSeries (Extended (α := α)) R) :=
    fun i j => monomialFactor m (universalRemainder f) (i,j)
  have hH : ∀ i j, Vanishes 1 (H i j) := by
    intro i j
    apply monomialFactor_vanishes m _ (a := 1) (b := 2) (universalRemainder_vanishes f hf)
    intro ij
    simp [m]
  have hfac := monomial_factorization m (universalRemainder f)
    (no_two_delta_coeff _ (dropDelta_remainder f) (dropDelta_pderiv_remainder f))
  have hm (i j : ι) : monomial (m (i,j)) (1 : R) = X (Sum.inr i) * X (Sum.inr j) := by
    simp only [m, X, monomial_mul_monomial, one_mul]
  refine ⟨H,hH,?_⟩
  have heq : universalRemainder f = ∑ i, ∑ j, X (Sum.inr i) * H i j * X (Sum.inr j) := by
    rw [hfac, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hm]
    dsimp [H]
    ring
  dsimp [universalRemainder, universalDifference] at heq
  linear_combination heq
end BoundaryOnly.FormalObstruction.FormalCorrection
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries
open scoped Classical
variable {R α ι : Type*} [CommRing R] [Fintype α] [Fintype ι]
theorem exists_first_remainder (f : MvPowerSeries (α ⊕ ι) R) :
    ∃ q : ι → MvPowerSeries (Extended (α := α) (ι := ι)) R,
      (∀ n, Vanishes (n+1) f → ∀ i, Vanishes n (q i)) ∧
      subst shiftedArguments f - subst baseArguments f = ∑ i, q i * X (Sum.inr i) := by
  let m : ι → (Extended (α := α) (ι := ι)) →₀ ℕ := fun i => Finsupp.single (Sum.inr i) 1
  let q := monomialFactor m (universalDifference f)
  refine ⟨q, ?_, ?_⟩
  · intro n hf i
    exact monomialFactor_vanishes m _ (universalDifference_vanishes f hf)
      (fun j => Finsupp.degree_single _ _) i
  · have hfac := monomial_factorization m (universalDifference f)
      (no_delta_coeff _ (dropDelta_difference f))
    change universalDifference f = _
    rw [hfac]
    apply Finset.sum_congr rfl
    intro i _
    change X (Sum.inr i) * q i = q i * X (Sum.inr i)
    exact mul_comm _ _
theorem exists_gradient_remainder (f : MvPowerSeries (α ⊕ ι) R) (hf : Vanishes 3 f) :
    ∃ G : Matrix ι ι (MvPowerSeries (Extended (α := α)) R),
      (∀ i j, Vanishes 1 (G i j)) ∧
      (∀ i, subst shiftedArguments (MvPowerSeries.pderiv (R := R) (Sum.inr i) f) -
          subst baseArguments (MvPowerSeries.pderiv (R := R) (Sum.inr i) f) =
        ∑ j, G i j * X (Sum.inr j)) := by
  choose G hG hdiff using fun i : ι => exists_first_remainder (MvPowerSeries.pderiv (R := R) (Sum.inr i) f)
  exact ⟨G, fun i j => hG i 1 (hf.pderiv _) j, hdiff⟩
end BoundaryOnly.FormalObstruction.FormalCorrection
end
end OAI
end

-- OAI.Algebra.AlgebraicObstruction.GraphCorrection
noncomputable section
namespace OAI
noncomputable section
open scoped BigOperators
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries Matrix
open scoped Classical
variable {R α ι σ : Type*} [CommRing R] [Fintype α] [Fintype ι] [Finite σ]
def shiftedGraph (x : (α ⊕ ι) → MvPowerSeries σ R) (δ : ι → MvPowerSeries σ R) :
    (α ⊕ ι) → MvPowerSeries σ R :=
  Sum.elim (fun a => x (.inl a)) (fun i => x (.inr i) + δ i)
omit [Fintype α] [Fintype ι] [Finite σ] in
theorem extended_centered [Fintype α] [Fintype ι] [Finite σ]
    (x : (α ⊕ ι) → MvPowerSeries σ R) (δ : ι → MvPowerSeries σ R)
    (hx : ∀ i, constantCoeff (x i) = 0) (hδ : ∀ i, constantCoeff (δ i) = 0) :
    ∀ j, constantCoeff (Sum.elim x δ j) = 0 := by
  intro j; cases j with
  | inl j => exact hx j
  | inr j => exact hδ j
theorem subst_extended_base (x : (α ⊕ ι) → MvPowerSeries σ R) (δ : ι → MvPowerSeries σ R)
    (hx : ∀ i, constantCoeff (x i) = 0) (hδ : ∀ i, constantCoeff (δ i) = 0)
    (f : MvPowerSeries (α ⊕ ι) R) :
    subst (Sum.elim x δ) (subst (baseArguments (R := R)) f) = subst x f := by
  let hs := hasSubst_of_constantCoeff_zero (extended_centered x δ hx hδ)
  rw [subst_comp_subst_apply (R := R) (hasSubst_of_constantCoeff_zero (baseArguments_centered (R := R) (α := α) (ι := ι))) hs]
  simp only [baseArguments, subst_X hs, Sum.elim_inl]
theorem subst_extended_shifted (x : (α ⊕ ι) → MvPowerSeries σ R) (δ : ι → MvPowerSeries σ R)
    (hx : ∀ i, constantCoeff (x i) = 0) (hδ : ∀ i, constantCoeff (δ i) = 0)
    (f : MvPowerSeries (α ⊕ ι) R) :
    subst (Sum.elim x δ) (subst (shiftedArguments (R := R)) f) = subst (shiftedGraph x δ) f := by
  let hs := hasSubst_of_constantCoeff_zero (extended_centered x δ hx hδ)
  rw [subst_comp_subst_apply (R := R) (hasSubst_of_constantCoeff_zero (shiftedArguments_centered (R := R) (α := α) (ι := ι))) hs]
  congr 1
  funext i
  cases i <;> simp only [shiftedArguments, shiftedGraph, Sum.elim_inl, Sum.elim_inr,
    subst_add hs, subst_X hs]
def gradientValue (f : MvPowerSeries (α ⊕ ι) R) (x : (α ⊕ ι) → MvPowerSeries σ R) :
    ι → MvPowerSeries σ R := fun i => subst x (MvPowerSeries.pderiv (R := R) (Sum.inr i) f)
theorem gradientValue_vanishes (f : MvPowerSeries (α ⊕ ι) R) (hf : Vanishes 3 f)
    (x : (α ⊕ ι) → MvPowerSeries σ R) (hx : ∀ i, constantCoeff (x i) = 0) :
    ∀ i, Vanishes 2 (gradientValue f x i) := by
  intro i
  exact (hf.pderiv _).subst x hx
theorem evaluated_remainder (f : MvPowerSeries (α ⊕ ι) R)
    (H : Matrix ι ι (MvPowerSeries (Extended (α := α)) R))
    (hH : subst shiftedArguments f = subst baseArguments f +
        (∑ i, X (Sum.inr i) * subst baseArguments (MvPowerSeries.pderiv (R := R) (Sum.inr i) f)) +
        ∑ i, ∑ j, X (Sum.inr i) * H i j * X (Sum.inr j))
    (x : (α ⊕ ι) → MvPowerSeries σ R) (δ : ι → MvPowerSeries σ R)
    (hx : ∀ i, constantCoeff (x i) = 0) (hδ : ∀ i, constantCoeff (δ i) = 0) :
    subst (shiftedGraph x δ) f = subst x f + dotProduct (gradientValue f x) δ +
      dotProduct δ ((fun i j => subst (Sum.elim x δ) (H i j)) *ᵥ δ) := by
  let hs := hasSubst_of_constantCoeff_zero (extended_centered x δ hx hδ)
  have hh := congrArg (substAlgHom hs) hH
  simp only [map_add, map_sum, map_mul, substAlgHom_apply, subst_X hs,
    Sum.elim_inr, subst_extended_shifted x δ hx hδ, subst_extended_base x δ hx hδ] at hh
  rw [hh]
  congr 2
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
theorem evaluated_first_remainder (f : MvPowerSeries (α ⊕ ι) R)
    (x : (α ⊕ ι) → MvPowerSeries σ R) (δ : ι → MvPowerSeries σ R)
    (hx : ∀ i, constantCoeff (x i) = 0) (hδ : ∀ i, constantCoeff (δ i) = 0) :
    ∃ q : ι → MvPowerSeries σ R,
      subst (shiftedGraph x δ) f - subst x f = dotProduct q δ := by
  obtain ⟨q,_,hq⟩ := exists_first_remainder f
  let hs := hasSubst_of_constantCoeff_zero (extended_centered x δ hx hδ)
  refine ⟨fun i => subst (Sum.elim x δ) (q i), ?_⟩
  have hh := congrArg (substAlgHom hs) hq
  simpa only [map_sub, map_sum, map_mul, substAlgHom_apply, subst_X hs,
    Sum.elim_inr, subst_extended_shifted x δ hx hδ, subst_extended_base x δ hx hδ,
    dotProduct] using hh
end BoundaryOnly.FormalObstruction.FormalCorrection
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries Matrix
open scoped Classical
variable {R α ι σ : Type*} [CommRing R] [Fintype α] [Fintype ι] [Finite σ]
omit [Finite σ] in
theorem mulVec_vanishes [Finite σ] {n : ℕ} (B : Matrix ι ι (MvPowerSeries σ R))
    (v : ι → MvPowerSeries σ R) (hv : ∀ i, Vanishes n (v i)) :
    ∀ i, Vanishes n ((B *ᵥ v) i) := by
  intro i
  exact Vanishes.sum Finset.univ _ (fun j _ => (hv j).mul_left (B i j))
omit [Finite σ] in
theorem quadratic_transpose [Finite σ] (B H : Matrix ι ι (MvPowerSeries σ R))
    (v : ι → MvPowerSeries σ R) :
    dotProduct (B *ᵥ v) (H *ᵥ (B *ᵥ v)) =
      dotProduct v ((B.transpose * H * B) *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
omit [Fintype α] [Fintype ι] [Finite σ] in
theorem shiftedGraph_jet [Fintype α] [Fintype ι] [Finite σ]
    {n : ℕ} (x : (α ⊕ ι) → MvPowerSeries σ R)
    (δ : ι → MvPowerSeries σ R) (hδ : ∀ i, Vanishes n (δ i)) :
    ∀ i, Jet n (shiftedGraph x δ i) (x i) := by
  intro i
  cases i with
  | inl a => exact Jet.refl _ _
  | inr i =>
    change Vanishes n ((x (.inr i) + δ i) - x (.inr i))
    simpa only [add_sub_cancel_left] using hδ i
theorem exists_zero_correction (f : MvPowerSeries (α ⊕ ι) R) (hf : Vanishes 3 f)
    (x : (α ⊕ ι) → MvPowerSeries σ R) (hx : ∀ i, constantCoeff (x i) = 0)
    (b : Matrix ι ι (MvPowerSeries σ R))
    (hg : subst x f = dotProduct (gradientValue f x) (b *ᵥ gradientValue f x)) :
    ∃ B : Matrix ι ι (MvPowerSeries σ R),
      subst (shiftedGraph x (B *ᵥ gradientValue f x)) f = 0 ∧
      (∀ i, Jet 2 (shiftedGraph x (B *ᵥ gradientValue f x) i) (x i)) := by
  obtain ⟨H,hH,hTaylor⟩ := exists_taylor_remainder f hf
  let v := gradientValue f x
  have hv : ∀ i, Vanishes 2 (v i) := gradientValue_vanishes f hf x hx
  obtain ⟨B,hB⟩ := exists_correction_matrix b H x v hH hx hv
  have hδ := mulVec_vanishes B v hv
  have hδ0 : ∀ i, constantCoeff ((B *ᵥ v) i) = 0 :=
    fun i => Vanishes.one_iff.mp ((hδ i).mono (by omega))
  refine ⟨B, ?_, shiftedGraph_jet x _ hδ⟩
  have ht := evaluated_remainder f H hTaylor x (B *ᵥ v) hx hδ0
  change subst (shiftedGraph x (B *ᵥ v)) f = _ at ht ⊢
  have heval : (fun i j => subst (Sum.elim x (B *ᵥ v)) (H i j)) = remainderValue H x v B := by
    funext i j
    unfold remainderValue
    congr 1
    funext k
    cases k <;> rfl
  rw [heval, quadratic_transpose B, hg] at ht
  have hz : b + B + B.transpose * remainderValue H x v B * B = 0 := by
    change B = -b - B.transpose * remainderValue H x v B * B at hB
    calc
      _ = b + (-b - B.transpose * remainderValue H x v B * B) +
        B.transpose * remainderValue H x v B * B := congrArg (fun A => b+A+B.transpose * remainderValue H x v B * B) hB
      _ = 0 := by abel
  rw [ht]
  change dotProduct v (b *ᵥ v) + dotProduct v (B *ᵥ v) +
    dotProduct v ((B.transpose * remainderValue H x v B * B) *ᵥ v) = 0
  rw [← dotProduct_add, ← add_mulVec, ← dotProduct_add, ← add_mulVec, hz]
  simp
end BoundaryOnly.FormalObstruction.FormalCorrection
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries Matrix
open scoped Classical
variable {R α ι σ : Type*} [CommRing R] [Fintype α] [Fintype ι] [Finite σ]
theorem evaluated_gradient_remainder (f : MvPowerSeries (α ⊕ ι) R) (hf : Vanishes 3 f)
    (x : (α ⊕ ι) → MvPowerSeries σ R) (δ : ι → MvPowerSeries σ R)
    (hx : ∀ i, constantCoeff (x i) = 0) (hδ : ∀ i, constantCoeff (δ i) = 0) :
    ∃ G : Matrix ι ι (MvPowerSeries σ R), (∀ i j, Vanishes 1 (G i j)) ∧
      gradientValue f (shiftedGraph x δ) = gradientValue f x + G *ᵥ δ := by
  obtain ⟨G,hG,hgrad⟩ := exists_gradient_remainder f hf
  let hs := hasSubst_of_constantCoeff_zero (extended_centered x δ hx hδ)
  refine ⟨fun i j => subst (Sum.elim x δ) (G i j), ?_, ?_⟩
  · intro i j
    exact (hG i j).subst _ (extended_centered x δ hx hδ)
  · funext i
    have hh := congrArg (substAlgHom hs) (hgrad i)
    simp only [map_sub, map_sum, map_mul, substAlgHom_apply, subst_X hs,
      Sum.elim_inr, subst_extended_shifted x δ hx hδ, subst_extended_base x δ hx hδ] at hh
    change gradientValue f (shiftedGraph x δ) i = gradientValue f x i + _
    change gradientValue f (shiftedGraph x δ) i - gradientValue f x i = _ at hh
    exact sub_eq_iff_eq_add.mp hh |>.trans (add_comm _ _)
omit [Finite σ] in
theorem matrix_one_add_isUnit [Finite σ] (M : Matrix ι ι (MvPowerSeries σ R))
    (hM : ∀ i j, Vanishes 1 (M i j)) : IsUnit (1 + M) := by
  have hc : (1 + M).map (constantCoeff (σ := σ) (R := R)) = 1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, map_add, Vanishes.one_iff.mp (hM i j), add_zero]
    simp only [Matrix.one_apply, apply_ite, map_one, map_zero]
    split_ifs <;> rfl
  apply ((1+M).isUnit_iff_isUnit_det).mpr
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det]
  change IsUnit (((1+M).map (constantCoeff (σ := σ) (R := R))).det)
  rw [hc, Matrix.det_one]
  exact isUnit_one
theorem gradient_transport (f : MvPowerSeries (α ⊕ ι) R) (hf : Vanishes 3 f)
    (x : (α ⊕ ι) → MvPowerSeries σ R) (hx : ∀ i, constantCoeff (x i) = 0)
    (B : Matrix ι ι (MvPowerSeries σ R)) :
    ∃ A : Matrix ι ι (MvPowerSeries σ R), IsUnit A ∧
      gradientValue f (shiftedGraph x (B *ᵥ gradientValue f x)) = A *ᵥ gradientValue f x := by
  let v := gradientValue f x
  have hv : ∀ i, Vanishes 2 (v i) := gradientValue_vanishes f hf x hx
  have hδ := mulVec_vanishes B v hv
  have hδ0 : ∀ i, constantCoeff ((B *ᵥ v) i) = 0 :=
    fun i => Vanishes.one_iff.mp ((hδ i).mono (by omega))
  obtain ⟨G,hG,hgrad⟩ := evaluated_gradient_remainder f hf x (B *ᵥ v) hx hδ0
  have hM : ∀ i j, Vanishes 1 ((G*B) i j) := by
    intro i j
    exact Vanishes.sum Finset.univ _ (fun k _ => (hG i k).mul_right (B k j))
  refine ⟨1+G*B, matrix_one_add_isUnit _ hM, ?_⟩
  rw [hgrad, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
def vectorIdeal (v : ι → MvPowerSeries σ R) : Ideal (MvPowerSeries σ R) :=
  Ideal.span (Set.range v)
omit [Fintype ι] [Finite σ] in
theorem vector_mem_vectorIdeal [Fintype ι] [Finite σ]
    (v : ι → MvPowerSeries σ R) (i : ι) :
    v i ∈ vectorIdeal v := Ideal.subset_span ⟨i,rfl⟩
theorem mulVec_mem_vectorIdeal (A : Matrix ι ι (MvPowerSeries σ R))
    (v : ι → MvPowerSeries σ R) (i : ι) : (A *ᵥ v) i ∈ vectorIdeal v := by
  apply Ideal.sum_mem
  intro j _
  exact Ideal.mul_mem_left _ _ (vector_mem_vectorIdeal v j)
theorem vectorIdeal_mulVec_le (A : Matrix ι ι (MvPowerSeries σ R))
    (v : ι → MvPowerSeries σ R) : vectorIdeal (A *ᵥ v) ≤ vectorIdeal v := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact mulVec_mem_vectorIdeal A v i
theorem vectorIdeal_unit_mulVec (A : Matrix ι ι (MvPowerSeries σ R))
    (hA : IsUnit A) (v : ι → MvPowerSeries σ R) : vectorIdeal (A *ᵥ v) = vectorIdeal v := by
  obtain ⟨u,rfl⟩ := hA
  apply le_antisymm (vectorIdeal_mulVec_le _ v)
  have h := vectorIdeal_mulVec_le (↑(u⁻¹) : Matrix ι ι (MvPowerSeries σ R)) ((↑u) *ᵥ v)
  simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using h
theorem gradient_ideal_transport (f : MvPowerSeries (α ⊕ ι) R) (hf : Vanishes 3 f)
    (x : (α ⊕ ι) → MvPowerSeries σ R) (hx : ∀ i, constantCoeff (x i) = 0)
    (B : Matrix ι ι (MvPowerSeries σ R)) :
    vectorIdeal (gradientValue f (shiftedGraph x (B *ᵥ gradientValue f x))) =
      vectorIdeal (gradientValue f x) := by
  obtain ⟨A,hA,h⟩ := gradient_transport f hf x hx B
  rw [h]
  exact vectorIdeal_unit_mulVec A hA _
theorem scalar_transport_mem (g : MvPowerSeries (α ⊕ ι) R)
    (x : (α ⊕ ι) → MvPowerSeries σ R) (hx : ∀ i, constantCoeff (x i) = 0)
    (v : ι → MvPowerSeries σ R) (hv : ∀ i, Vanishes 2 (v i))
    (B : Matrix ι ι (MvPowerSeries σ R)) :
    subst (shiftedGraph x (B *ᵥ v)) g - subst x g ∈ vectorIdeal v := by
  have hδ := mulVec_vanishes B v hv
  have hδ0 : ∀ i, constantCoeff ((B *ᵥ v) i) = 0 :=
    fun i => Vanishes.one_iff.mp ((hδ i).mono (by omega))
  obtain ⟨q,hq⟩ := evaluated_first_remainder g x (B *ᵥ v) hx hδ0
  rw [hq]
  apply Ideal.sum_mem
  intro i _
  exact Ideal.mul_mem_left _ _ (mulVec_mem_vectorIdeal B v i)
end BoundaryOnly.FormalObstruction.FormalCorrection
end
end OAI
end

-- OAI.Algebra.AlgebraicObstruction.ImplicitFunction
noncomputable section
namespace OAI
noncomputable section
open scoped BigOperators
namespace BoundaryOnly.FormalObstruction.FormalCorrection
open MvPowerSeries Matrix
open scoped Classical
variable {R α ι : Type*} [CommRing R] [Fintype ι]
def centeredPart (f : MvPowerSeries α R) : MvPowerSeries α R := f - C (constantCoeff f)
theorem centeredPart_centered [Fintype α] (f : MvPowerSeries α R) :
    constantCoeff (centeredPart f) = 0 := by
  simp [centeredPart]
theorem centeredPart_eq [Fintype α] {f : MvPowerSeries α R} (hf : constantCoeff f = 0) :
    centeredPart f = f := by simp [centeredPart,hf]
theorem centeredPart_jet [Fintype α] {n : ℕ} {f g : MvPowerSeries α R} (h : Jet n f g) :
    Jet n (centeredPart f) (centeredPart g) := by
  by_cases hn : n = 0
  · subst n; exact Vanishes.all _
  · have hc : constantCoeff f = constantCoeff g :=
      Jet.iff_coeff.mp h 0 (by simpa using Nat.pos_of_ne_zero hn)
    rw [centeredPart,centeredPart,hc]
    exact h.sub (Jet.refl _ _)
variable [Fintype α]
theorem quadratic_subst_contracts (H : MvPowerSeries (α ⊕ ι) R) (hH : Vanishes 2 H)
    (f g : ι → MvPowerSeries α R) {n : ℕ}
    (hfg : ∀ i, Jet n (f i) (g i)) :
    Jet (n+1) (subst (Sum.elim X (fun i => centeredPart (f i))) H)
      (subst (Sum.elim X (fun i => centeredPart (g i))) H) := by
  let x : (α ⊕ ι) → MvPowerSeries α R := Sum.elim X (fun i => centeredPart (g i))
  let δ : ι → MvPowerSeries α R := fun i => centeredPart (f i)-centeredPart (g i)
  have hx : ∀ j, constantCoeff (x j) = 0 := by
    intro j; cases j <;> simp [x,centeredPart_centered]
  have hδ : ∀ j, constantCoeff (δ j) = 0 := by
    intro j; simp [δ,centeredPart_centered]
  have hext := extended_centered x δ hx hδ
  let hs := hasSubst_of_constantCoeff_zero hext
  obtain ⟨q,hq,hfact⟩ := exists_first_remainder H
  have hq' : ∀ i, Vanishes 1 (subst (Sum.elim x δ) (q i)) :=
    fun i => (hq 1 hH i).subst _ hext
  have hfact' := congrArg (substAlgHom hs) hfact
  simp only [map_sub,map_sum,map_mul,substAlgHom_apply,subst_X hs,Sum.elim_inr,
    subst_extended_shifted x δ hx hδ,subst_extended_base x δ hx hδ] at hfact'
  have harg : shiftedGraph x δ = Sum.elim X (fun i => centeredPart (f i)) := by
    funext j
    cases j <;> simp [shiftedGraph,x,δ]
  change Vanishes (n+1) _
  rw [← harg]
  change Vanishes (n+1) (subst (shiftedGraph x δ) H-subst x H)
  rw [hfact']
  exact Vanishes.sum _ _ fun i _ => by
    simpa only [Nat.add_comm 1 n] using (hq' i).mul (centeredPart_jet (hfg i))
def implicitOperator (L : ι → MvPowerSeries α R)
    (H : ι → MvPowerSeries (α ⊕ ι) R) (w : ι → MvPowerSeries α R) :
    ι → MvPowerSeries α R := fun i =>
  L i + subst (Sum.elim X (fun j => centeredPart (w j))) (H i)
theorem implicitOperator_contracts (L : ι → MvPowerSeries α R)
    (H : ι → MvPowerSeries (α ⊕ ι) R) (hH : ∀ i, Vanishes 2 (H i)) :
    ∀ n f g, Close n f g → Close (n+1) (implicitOperator L H f) (implicitOperator L H g) := by
  intro n f g h i e he
  have hj := quadratic_subst_contracts (H i) (hH i) f g
    (fun j => Jet.iff_coeff.mpr (h j))
  simpa only [implicitOperator,map_add] using congrArg (fun z => coeff e (L i)+z)
    (Jet.iff_coeff.mp hj e he)
theorem implicitOperator_centered (L : ι → MvPowerSeries α R)
    (H : ι → MvPowerSeries (α ⊕ ι) R)
    (hL : ∀ i, constantCoeff (L i) = 0) (hH : ∀ i, Vanishes 2 (H i))
    (w : ι → MvPowerSeries α R) : ∀ i, constantCoeff (implicitOperator L H w i) = 0 := by
  intro i
  have hargs : ∀ j, constantCoeff (Sum.elim X (fun j => centeredPart (w j)) j) = 0 := by
    intro j; cases j <;> simp [centeredPart_centered]
  have hz := Vanishes.one_iff.mp (((hH i).subst _ hargs).mono (by omega : 1 ≤ 2))
  simpa only [implicitOperator,map_add,hL,zero_add] using hz
theorem centered_implicit_solution (L : ι → MvPowerSeries α R)
    (H : ι → MvPowerSeries (α ⊕ ι) R)
    (hL : ∀ i, constantCoeff (L i) = 0) (hH : ∀ i, Vanishes 2 (H i)) :
    ∃! w : ι → MvPowerSeries α R,
      (∀ i, constantCoeff (w i) = 0) ∧
      (∀ i, w i = L i + subst (Sum.elim X w) (H i)) := by
  let T := implicitOperator L H
  have hT := implicitOperator_contracts L H hH
  have hw : T (fixedPoint T) = fixedPoint T := fixedPoint_eq T hT
  have hcenter : ∀ i, constantCoeff (fixedPoint T i) = 0 := by
    rw [← hw]; exact implicitOperator_centered L H hL hH _
  refine ⟨fixedPoint T,⟨hcenter,?_⟩,?_⟩
  · intro i
    have he := congrFun hw i
    simpa only [T,implicitOperator,centeredPart_eq (hcenter _)] using he.symm
  · intro w ⟨hc,hw⟩
    apply fixedPoint_unique T hT
    funext i
    simpa only [T,implicitOperator,centeredPart_eq (hc _)] using (hw i).symm
end BoundaryOnly.FormalObstruction.FormalCorrection
end
end OAI
end
