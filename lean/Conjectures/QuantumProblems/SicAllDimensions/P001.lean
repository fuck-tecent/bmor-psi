import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.PNat.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Unimodular
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.NormTrace
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Trace.Basic

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
namespace SIC
abbrev ComplexGaloisAutomorphism := ℂ ≃ₐ[ℚ] ℂ
def SwitchesSqrt (g : ComplexGaloisAutomorphism) (Δ : ℤ) : Prop :=
  g (Real.sqrt (Δ : ℝ)) = -(Real.sqrt (Δ : ℝ) : ℂ)
theorem map_eq_self_or_neg_of_sq_eq_ratCast (g : ComplexGaloisAutomorphism) {y : ℂ} {r : ℚ}
    (hy : y ^ 2 = (r : ℂ)) : g y = y ∨ g y = -y := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hy, map_ratCast]
theorem norm_map_eq_of_sq_eq_ratCast (g : ComplexGaloisAutomorphism) {y : ℂ} {r : ℚ}
    (hy : y ^ 2 = (r : ℂ)) : ‖g y‖ = ‖y‖ := by
  rcases map_eq_self_or_neg_of_sq_eq_ratCast g hy with h | h <;> simp [h]
theorem norm_eq_one_of_norm_pow_eq_one {x : ℂ} {m : ℕ} (hm : m ≠ 0) (h : ‖x ^ m‖ = 1) :
    ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hm).mp (by rwa [← norm_pow])
theorem exp_two_pi_I_ratCast_pow_den (q : ℚ) :
    Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) ^ q.den = 1 :=
  (Complex.isPrimitiveRoot_exp_rat q).pow_eq_one
lemma exp_two_pi_I_eq_of_sub_intCast (a b : ℂ) (k : ℤ) (hab : a - b = (k : ℂ)) :
    Complex.exp (2 * Real.pi * Complex.I * a) = Complex.exp (2 * Real.pi * Complex.I * b) := by
  have ha : a = b + (k : ℂ) := by linear_combination hab
  rw [ha, mul_add, Complex.exp_add,
    show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) from
      by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]
theorem exp_two_pi_I_ratCast_eq_one_iff (q : ℚ) :
    Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) = 1 ↔ ∃ n : ℤ, q = n := by
  have hf : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hc : (q : ℂ) = (n : ℂ) := mul_left_cancel₀ hf (by simpa only [mul_comm] using hn)
    exact_mod_cast hc
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring
theorem norm_map_exp_two_pi_I_ratCast (g : ComplexGaloisAutomorphism) (q : ℚ) :
    ‖g (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)))‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := q.den)
  · rw [← map_pow, exp_two_pi_I_ratCast_pow_den, map_one]
  · exact q.den_ne_zero
end SIC
end
end

section
noncomputable section
namespace SIC
def algEquivOfRingEquiv (g : ℂ ≃+* ℂ) : ComplexGaloisAutomorphism :=
  g.toRatAlgEquiv
theorem exists_ringEquiv_extending (K : Type*) [Field K] [Algebra K ℂ] (σ : K ≃+* K) :
    ∃ g : ℂ ≃+* ℂ, ∀ k : K, g (algebraMap K ℂ k) = algebraMap K ℂ (σ k) := by
  have : FaithfulSMul K ℂ :=
    (faithfulSMul_iff_algebraMap_injective K ℂ).mpr (algebraMap K ℂ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  have : IsAlgClosure (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) ℂ :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  set e : Algebra.adjoin K (Set.range ((↑) : s → ℂ)) ≃+*
      Algebra.adjoin K (Set.range ((↑) : s → ℂ)) :=
    hs.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv (↥s) σ).trans hs.1.aevalEquiv.toRingEquiv) with he
  have hbase : ∀ k : K,
      e (algebraMap K (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) k) =
        algebraMap K (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) (σ k) := by
    intro k
    rw [he]
    simp only [RingEquiv.coe_trans, Function.comp_apply, AlgEquiv.coe_ringEquiv,
      AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, RingEquiv.coe_toRingHom]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun k => ?_⟩
  rw [IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) ℂ k,
    IsAlgClosure.equivOfEquiv_algebraMap, hbase,
    ← IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) ℂ (σ k)]
theorem exists_algEquiv_extending (K : Type*) [Field K] [Algebra K ℂ] (σ : K ≃+* K) :
    ∃ g : ComplexGaloisAutomorphism, ∀ k : K, g (algebraMap K ℂ k) = algebraMap K ℂ (σ k) := by
  obtain ⟨g, hg⟩ := exists_ringEquiv_extending K σ
  exact ⟨algEquivOfRingEquiv g, hg⟩
theorem exists_switchesSqrt {Δ : ℤ} (hΔ : 0 < Δ) (hsq : ¬ IsSquare Δ) :
    ∃ g : ComplexGaloisAutomorphism, SwitchesSqrt g Δ := by
  let K := QuadraticAlgebra ℚ (Δ : ℚ) 0
  have : Fact (¬ IsSquare (Δ : ℚ)) := ⟨fun h ↦ hsq (Rat.isSquare_intCast_iff.mp h)⟩
  have hroot : (Real.sqrt (Δ : ℝ) : ℂ) * (Real.sqrt (Δ : ℝ) : ℂ) =
      (Δ : ℚ) • (1 : ℂ) + (0 : ℚ) • (Real.sqrt (Δ : ℝ) : ℂ) := by
    simp only [Algebra.smul_def, map_intCast, mul_one, ← sq]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast hΔ.le)]
    simp
  let f : K →ₐ[ℚ] ℂ := QuadraticAlgebra.lift ⟨(Real.sqrt (Δ : ℝ) : ℂ), hroot⟩
  let _ : Algebra K ℂ := f.toRingHom.toAlgebra
  have hmap : algebraMap K ℂ (QuadraticAlgebra.omega : K) =
      (Real.sqrt (Δ : ℝ) : ℂ) := by
    change f QuadraticAlgebra.omega = _
    change (QuadraticAlgebra.omega : K).re • (1 : ℂ) +
      (QuadraticAlgebra.omega : K).im • (Real.sqrt (Δ : ℝ) : ℂ) = _
    simp
  have hstar : starRingAut (QuadraticAlgebra.omega : K) =
      -(QuadraticAlgebra.omega : K) := by
    change star (QuadraticAlgebra.omega : K) = _
    ext <;> simp
  obtain ⟨g, hg⟩ := exists_algEquiv_extending K starRingAut
  refine ⟨g, ?_⟩
  have h := hg (QuadraticAlgebra.omega : K)
  rw [hmap, hstar, map_neg, hmap] at h
  exact h
end SIC
end
end

section
noncomputable section
namespace SIC
namespace DegreeTwoAlgebra
noncomputable def basisFinTwo (R M : Type*) [Semiring R] [StrongRankCondition R]
    [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (hfin : Module.finrank R M = 2) : Module.Basis (Fin 2) R M :=
  Module.finBasisOfFinrankEq R M hfin
lemma charpoly_lmul_eq_trace_norm_of_basis (R S : Type*) [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S]
    (b : Module.Basis (Fin 2) R S) (x : S) :
    (Algebra.lmul R S x).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (Algebra.trace R S x) * Polynomial.X +
        Polynomial.C (Algebra.norm R x) := by
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul R S x) b]
  change (Algebra.leftMulMatrix b x).charpoly = _
  rw [Matrix.charpoly_fin_two, Algebra.trace_eq_matrix_trace b,
    Algebra.norm_eq_matrix_det b]
lemma sq_eq_trace_mul_sub_norm_of_basis (R S : Type*) [CommRing R] [Nontrivial R]
    [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S]
    (b : Module.Basis (Fin 2) R S) (x : S) :
    x ^ 2 = algebraMap R S (Algebra.trace R S x) * x -
      algebraMap R S (Algebra.norm R x) := by
  have h := Algebra.aeval_self_charpoly_lmul (R := R) x
  rw [charpoly_lmul_eq_trace_norm_of_basis R S b x] at h
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C] at h
  linear_combination h
end DegreeTwoAlgebra
end SIC
end
end

section
namespace SIC
abbrev IsFundamentalDiscriminant (Δ : ℤ) : Prop := Int.IsFundamentalDiscr Δ
lemma isFundamentalDiscriminant_iff_squarefree {Δ : ℤ} :
    IsFundamentalDiscriminant Δ ↔
      (Squarefree Δ ∧ Δ % 4 = 1) ∨
        ∃ D : ℤ, Squarefree D ∧ (D % 4 = 2 ∨ D % 4 = 3) ∧ Δ = 4 * D := by
  rw [IsFundamentalDiscriminant, Int.isFundamentalDiscr_iff_squarefree]
  constructor
  · rintro (⟨hmod, hsq⟩ | ⟨hmod, hsq, hres⟩)
    · exact Or.inl ⟨hsq, hmod⟩
    · exact Or.inr ⟨Δ / 4, hsq, hres,
        (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)).symm⟩
  · rintro (⟨hsq, hmod⟩ | ⟨D, hsq, hres, rfl⟩)
    · exact Or.inl ⟨hmod, hsq⟩
    · exact Or.inr (by simpa using And.intro hsq hres)
lemma IsFundamentalDiscriminant.emod_four {Δ : ℤ} (h : IsFundamentalDiscriminant Δ) :
    Δ % 4 = 0 ∨ Δ % 4 = 1 :=
  h.emod_four_eq_zero_or_one
end SIC
end

section
noncomputable section
namespace SIC
open Module NumberField
variable {K : Type*} [Field K] [NumberField K]
private lemma exists_quadraticIntegralBasisOne (hfin : Module.finrank ℚ K = 2) :
    ∃ b : Basis (Fin 2) ℤ (NumberField.RingOfIntegers K), b 0 = 1 := by
  apply Module.IsUnimodular.exists_basis_zero_eq
    (show Module.finrank ℤ (NumberField.RingOfIntegers K) = 2 by
      rw [NumberField.RingOfIntegers.rank, hfin])
  exact Module.Free.isUnimodular_one
noncomputable def quadraticIntegralBasisOne (hfin : Module.finrank ℚ K = 2) :
    Basis (Fin 2) ℤ (NumberField.RingOfIntegers K) :=
  (exists_quadraticIntegralBasisOne hfin).choose
@[simp]
lemma quadraticIntegralBasisOne_zero (hfin : Module.finrank ℚ K = 2) :
    quadraticIntegralBasisOne hfin 0 = 1 :=
  (exists_quadraticIntegralBasisOne hfin).choose_spec
noncomputable def quadraticIntegralGenerator (hfin : Module.finrank ℚ K = 2) :
    NumberField.RingOfIntegers K :=
  quadraticIntegralBasisOne hfin 1
lemma quadratic_sq_eq_trace_mul_sub_norm (hfin : Module.finrank ℚ K = 2)
    (x : NumberField.RingOfIntegers K) :
    x ^ 2 = algebraMap ℤ (NumberField.RingOfIntegers K)
        (Algebra.trace ℤ (NumberField.RingOfIntegers K) x) * x -
      algebraMap ℤ (NumberField.RingOfIntegers K)
        (Algebra.norm ℤ x) := by
  let b := quadraticIntegralBasisOne hfin
  exact DegreeTwoAlgebra.sq_eq_trace_mul_sub_norm_of_basis ℤ _ b x
lemma quadratic_discr_eq_trace_sq_sub_four_norm (hfin : Module.finrank ℚ K = 2) :
    NumberField.discr K =
      Algebra.trace ℤ (NumberField.RingOfIntegers K) (quadraticIntegralGenerator hfin) ^ 2 -
        4 * Algebra.norm ℤ (quadraticIntegralGenerator hfin) := by
  let b := quadraticIntegralBasisOne hfin
  let w := quadraticIntegralGenerator hfin
  let t := Algebra.trace ℤ (NumberField.RingOfIntegers K) w
  let n := Algebra.norm ℤ w
  have hfinO : Module.finrank ℤ (NumberField.RingOfIntegers K) = 2 := by
    rw [NumberField.RingOfIntegers.rank, hfin]
  have hone : Algebra.trace ℤ (NumberField.RingOfIntegers K) 1 = 2 := by
    simpa [hfinO] using
      (Algebra.trace_algebraMap (R := ℤ) (S := NumberField.RingOfIntegers K) 1)
  have hsq := congrArg (Algebra.trace ℤ (NumberField.RingOfIntegers K))
    (quadratic_sq_eq_trace_mul_sub_norm hfin w)
  have htrsq : Algebra.trace ℤ (NumberField.RingOfIntegers K) (w ^ 2) = t ^ 2 - 2 * n := by
    simp only [map_sub] at hsq
    rw [← Algebra.smul_def] at hsq
    simp only [map_smul, Algebra.trace_algebraMap, hfinO, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul] at hsq
    simpa [t, n, pow_two] using hsq
  change NumberField.discr K = t ^ 2 - 4 * n
  rw [← NumberField.discr_eq_discr K b, Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  change Algebra.trace ℤ (NumberField.RingOfIntegers K) (b 0 * b 0) *
      Algebra.trace ℤ (NumberField.RingOfIntegers K) (b 1 * b 1) -
      Algebra.trace ℤ (NumberField.RingOfIntegers K) (b 0 * b 1) *
        Algebra.trace ℤ (NumberField.RingOfIntegers K) (b 1 * b 0) = t ^ 2 - 4 * n
  have hb0 : b 0 = 1 := quadraticIntegralBasisOne_zero hfin
  have hb1 : b 1 = w := rfl
  rw [hb0, hb1]
  simp only [one_mul, mul_one]
  rw [← pow_two, htrsq, hone]
  change 2 * (t ^ 2 - 2 * n) - t * t = t ^ 2 - 4 * n
  ring
private lemma isUnit_of_isIntegral_generator_sub_div (hfin : Module.finrank ℚ K = 2)
    (p r : ℤ) (hp : p ≠ 0)
    (hint : IsIntegral ℤ
      ((algebraMap ℤ K p)⁻¹ *
        ((quadraticIntegralGenerator hfin : NumberField.RingOfIntegers K) : K) -
          (algebraMap ℤ K p)⁻¹ * algebraMap ℤ K r)) :
    IsUnit p := by
  let b := quadraticIntegralBasisOne hfin
  let w := quadraticIntegralGenerator hfin
  let x : K := (algebraMap ℤ K p)⁻¹ * (w : K) -
    (algebraMap ℤ K p)⁻¹ * algebraMap ℤ K r
  let ox : NumberField.RingOfIntegers K := ⟨x, hint⟩
  have hpK : algebraMap ℤ K p ≠ 0 := by
    simpa using (Int.cast_ne_zero.mpr hp : (p : K) ≠ 0)
  have heq : p • ox = w - algebraMap ℤ (NumberField.RingOfIntegers K) r := by
    have heqK : (p : K) * x = (w : K) - (r : K) := by
      dsimp [x]
      field_simp
    apply Subtype.ext
    change algebraMap (NumberField.RingOfIntegers K) K (p • ox) =
      algebraMap (NumberField.RingOfIntegers K) K
        (w - algebraMap ℤ (NumberField.RingOfIntegers K) r)
    rw [map_sub, map_zsmul]
    simp only [← RingOfIntegers.coe_eq_algebraMap]
    have hox : ((ox : NumberField.RingOfIntegers K) : K) = x := rfl
    rw [hox]
    simpa [smul_eq_mul] using heqK
  have hcoord := congrArg (fun z : NumberField.RingOfIntegers K ↦ b.repr z 1) heq
  have hb0 : b 0 = 1 := quadraticIntegralBasisOne_zero hfin
  have hb1 : b 1 = w := rfl
  have honeCoord : b.repr (1 : NumberField.RingOfIntegers K) 1 = 0 := by
    rw [← hb0, Basis.repr_self]
    simp
  have hwCoord : b.repr w 1 = 1 := by
    rw [← hb1, Basis.repr_self]
    simp
  have hrCoord : b.repr (r : NumberField.RingOfIntegers K) 1 = 0 := by
    have hr : (r : NumberField.RingOfIntegers K) =
        r • (1 : NumberField.RingOfIntegers K) := by
      simp [Algebra.smul_def]
    rw [hr]
    rw [map_smul]
    simp [Finsupp.smul_apply, honeCoord]
  have hmul : p * b.repr ox 1 = 1 := by
    rw [map_smul, map_sub] at hcoord
    simpa [Finsupp.smul_apply, hwCoord, hrCoord] using hcoord
  rw [isUnit_iff_exists_inv]
  exact ⟨b.repr ox 1, hmul⟩
private lemma isIntegral_generator_sub_div_of_relations (hfin : Module.finrank ℚ K = 2)
    (p r q c : ℤ) (hp : p ≠ 0)
    (ht : 2 * r -
      Algebra.trace ℤ (NumberField.RingOfIntegers K) (quadraticIntegralGenerator hfin) = p * q)
    (hn : r ^ 2 -
        Algebra.trace ℤ (NumberField.RingOfIntegers K) (quadraticIntegralGenerator hfin) * r +
        Algebra.norm ℤ (quadraticIntegralGenerator hfin) = p ^ 2 * c) :
    IsIntegral ℤ
      ((algebraMap ℤ K p)⁻¹ *
        ((quadraticIntegralGenerator hfin : NumberField.RingOfIntegers K) : K) -
          (algebraMap ℤ K p)⁻¹ * algebraMap ℤ K r) := by
  let w := quadraticIntegralGenerator hfin
  let t := Algebra.trace ℤ (NumberField.RingOfIntegers K) w
  let n := Algebra.norm ℤ w
  let x : K := (algebraMap ℤ K p)⁻¹ * (w : K) -
    (algebraMap ℤ K p)⁻¹ * algebraMap ℤ K r
  refine ⟨Polynomial.X ^ 2 + Polynomial.C q * Polynomial.X + Polynomial.C c,
    by monicity <;> norm_num, ?_⟩
  have hpK : (p : K) ≠ 0 := Int.cast_ne_zero.mpr hp
  have hwO := quadratic_sq_eq_trace_mul_sub_norm hfin w
  have hw : (w : K) ^ 2 = (t : K) * (w : K) - (n : K) := by
    have := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hwO
    simpa [t, n, Algebra.smul_def, ← RingOfIntegers.coe_eq_algebraMap] using this
  have htK := congrArg (fun z : ℤ ↦ (z : K)) ht
  have hnK := congrArg (fun z : ℤ ↦ (z : K)) hn
  change Polynomial.eval₂ (algebraMap ℤ K) x
    (Polynomial.X ^ 2 + Polynomial.C q * Polynomial.X + Polynomial.C c) = 0
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C]
  dsimp [x]
  field_simp
  push_cast at htK hnK
  change (2 : K) * (r : K) - (t : K) = (p : K) * (q : K) at htK
  change (r : K) ^ 2 - (t : K) * (r : K) + (n : K) =
    (p : K) ^ 2 * (c : K) at hnK
  linear_combination hw - hnK - ((w : K) - (r : K)) * htK
theorem isFundamentalDiscriminant_numberField_discr
    (hfin : Module.finrank ℚ K = 2) :
    IsFundamentalDiscriminant (NumberField.discr K) := by
  rw [isFundamentalDiscriminant_iff_squarefree]
  let w := quadraticIntegralGenerator hfin
  let t := Algebra.trace ℤ (NumberField.RingOfIntegers K) w
  let n := Algebra.norm ℤ w
  have hdisc : NumberField.discr K = t ^ 2 - 4 * n :=
    quadratic_discr_eq_trace_sq_sub_four_norm hfin
  have htwo : ¬ IsUnit (2 : ℤ) := by
    rw [Int.isUnit_iff]
    omega
  rcases t.even_or_odd with htEven | htOdd
  · rcases htEven with ⟨s, hs⟩
    have ht : t = 2 * s := by omega
    let D := s ^ 2 - n
    have hdiscD : NumberField.discr K = 4 * D := by
      rw [hdisc, ht]
      dsimp [D]
      ring
    refine Or.inr ⟨D, ?_, ?_, hdiscD⟩
    · intro x hx
      by_cases hx0 : x = 0
      · subst x
        have hD0 : D = 0 := by simpa using hx
        exact False.elim (NumberField.discr_ne_zero K (by simp [hdiscD, hD0]))
      obtain ⟨u, hu⟩ := hx
      have hD : D = x ^ 2 * u := by
        simpa [pow_two] using hu
      have hIntegral := isIntegral_generator_sub_div_of_relations hfin x s 0 (-u) hx0
        (by change 2 * s - t = x * 0; omega) (by
          change s ^ 2 - t * s + n = x ^ 2 * -u
          rw [ht]
          have : s ^ 2 - n = x ^ 2 * u := by simpa [D] using hD
          linear_combination -this)
      exact isUnit_of_isIntegral_generator_sub_div hfin x s hx0 hIntegral
    · have hnonneg : 0 ≤ D % 4 := Int.emod_nonneg D (by norm_num)
      have hlt : D % 4 < 4 := Int.emod_lt_of_pos D (by norm_num)
      have hcases : D % 4 = 0 ∨ D % 4 = 1 ∨ D % 4 = 2 ∨ D % 4 = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · exfalso
        have hdvd : (4 : ℤ) ∣ D := Int.dvd_iff_emod_eq_zero.mpr h0
        obtain ⟨u, hu⟩ := hdvd
        have hIntegral := isIntegral_generator_sub_div_of_relations hfin 2 s 0 (-u)
          (by norm_num) (by change 2 * s - t = 2 * 0; omega) (by
            change s ^ 2 - t * s + n = (2 : ℤ) ^ 2 * -u
            rw [ht]
            have hDu : D = 4 * u := by simpa [mul_comm] using hu
            dsimp [D] at hDu
            linear_combination -hDu)
        exact htwo (isUnit_of_isIntegral_generator_sub_div hfin 2 s (by norm_num) hIntegral)
      · exfalso
        have hsubmod : (D - 1) % 4 = 0 := by omega
        have hdvd : (4 : ℤ) ∣ D - 1 := Int.dvd_iff_emod_eq_zero.mpr hsubmod
        obtain ⟨u, hu⟩ := hdvd
        have hIntegral := isIntegral_generator_sub_div_of_relations hfin 2 (s + 1) 1 (-u)
          (by norm_num) (by change 2 * (s + 1) - t = 2 * 1; omega) (by
            change (s + 1) ^ 2 - t * (s + 1) + n = (2 : ℤ) ^ 2 * -u
            rw [ht]
            have hDu : D - 1 = 4 * u := by simpa [mul_comm] using hu
            dsimp [D] at hDu
            linear_combination -hDu)
        exact htwo
          (isUnit_of_isIntegral_generator_sub_div hfin 2 (s + 1) (by norm_num) hIntegral)
      · exact Or.inl h2
      · exact Or.inr h3
  · rcases htOdd with ⟨s, hs⟩
    have ht : t = 2 * s + 1 := by omega
    refine Or.inl ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨u, hu⟩ := hx
      have hxu : NumberField.discr K = x ^ 2 * u := by
        simpa [pow_two] using hu
      rcases x.even_or_odd with hxEven | hxOdd
      · rcases hxEven with ⟨k, hk⟩
        have hxk : x = 2 * k := by omega
        exfalso
        rw [hdisc, ht, hxk] at hxu
        have hcontra : 4 * (s ^ 2 + s - n) + 1 = 4 * (k ^ 2 * u) := by
          calc
            4 * (s ^ 2 + s - n) + 1 = (2 * s + 1) ^ 2 - 4 * n := by ring
            _ = (2 * k) ^ 2 * u := hxu
            _ = 4 * (k ^ 2 * u) := by ring
        omega
      · rcases hxOdd with ⟨k, hk⟩
        have hxk : x = 2 * k + 1 := by omega
        let r := (k + 1) * t
        let c := n + k * (k + 1) * u
        have htsq : t ^ 2 = 4 * n + x ^ 2 * u := by
          calc
            t ^ 2 = (t ^ 2 - 4 * n) + 4 * n := by ring
            _ = NumberField.discr K + 4 * n := by rw [hdisc]
            _ = x ^ 2 * u + 4 * n := by rw [hxu]
            _ = 4 * n + x ^ 2 * u := by ring
        have hIntegral := isIntegral_generator_sub_div_of_relations hfin x r t c
          (by
            intro hx0
            rw [hx0] at hxk
            omega)
          (by
            dsimp [r]
            rw [hxk]
            ring)
          (by
            dsimp [r, c]
            calc
              ((k + 1) * t) ^ 2 - t * ((k + 1) * t) + n =
                  k * (k + 1) * t ^ 2 + n := by ring
              _ = k * (k + 1) * (4 * n + x ^ 2 * u) + n := by rw [htsq]
              _ = x ^ 2 * (n + k * (k + 1) * u) := by rw [hxk]; ring)
        exact isUnit_of_isIntegral_generator_sub_div hfin x r
          (by
            intro hx0
            rw [hx0] at hxk
            omega) hIntegral
    · have heq : NumberField.discr K = 4 * (s ^ 2 + s - n) + 1 := by
        rw [hdisc, ht]
        ring
      rw [heq]
      omega
theorem not_isSquare_numberField_discr (hfin : Module.finrank ℚ K = 2) :
    ¬ IsSquare (NumberField.discr K) := by
  rintro ⟨m, hm⟩
  have hgt : 2 < |NumberField.discr K| :=
    NumberField.abs_discr_gt_two (by rw [hfin]; norm_num)
  rcases isFundamentalDiscriminant_iff_squarefree.mp
    (isFundamentalDiscriminant_numberField_discr (K := K) hfin) with
    ⟨hsq, -⟩ | ⟨D, hD, hD4, hDeq⟩
  ·
    have hu : IsUnit m := hsq m ⟨1, by rw [hm]; ring⟩
    rcases Int.isUnit_iff.mp hu with rfl | rfl <;> rw [hm] at hgt <;> norm_num at hgt
  ·
    rw [hDeq] at hm
    have hmeven : ∃ k : ℤ, m = 2 * k := by
      rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, by omega⟩
      · exfalso
        obtain ⟨u, hu⟩ : ∃ u : ℤ, m * m = 4 * u + 1 := ⟨k * k + k, by rw [hk]; ring⟩
        omega
    obtain ⟨k, rfl⟩ := hmeven
    have hDk : D = k * k := by nlinarith
    have hu : IsUnit k := hD k ⟨1, by rw [hDk]; ring⟩
    rcases Int.isUnit_iff.mp hu with rfl | rfl <;> rw [hDk] at hD4 <;> omega
theorem exists_int_add_mul_quadraticIntegralGenerator
    (hfin : Module.finrank ℚ K = 2) (x : NumberField.RingOfIntegers K) :
    ∃ a b : ℤ, (x : K) = (a : K) +
      (b : K) * ((quadraticIntegralGenerator hfin : NumberField.RingOfIntegers K) : K) := by
  let basis := quadraticIntegralBasisOne hfin
  refine ⟨basis.repr x 0, basis.repr x 1, ?_⟩
  have hx : x =
      basis.repr x 0 • (1 : NumberField.RingOfIntegers K) +
        basis.repr x 1 • quadraticIntegralGenerator hfin := by
    calc
      x = ∑ i, basis.repr x i • basis i := (basis.sum_repr x).symm
      _ = basis.repr x 0 • (1 : NumberField.RingOfIntegers K) +
          basis.repr x 1 • quadraticIntegralGenerator hfin := by
        simp [Fin.sum_univ_two, basis, quadraticIntegralGenerator]
  have hxK := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hx
  simpa [map_zsmul, zsmul_eq_mul, ← RingOfIntegers.coe_eq_algebraMap] using hxK
end SIC
end
end

section
noncomputable section
namespace SIC
open NumberField NumberField.InfinitePlace
noncomputable def realEmbeddingAt (K : Type*) [Field K] [_numberFieldK : NumberField K]
    [NumberField.IsTotallyReal K] (w : InfinitePlace K) : K →+* ℝ :=
  embedding_of_isReal (NumberField.IsTotallyReal.isReal w)
lemma realEmbeddingAt_coe_ne_zero {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {a : NumberField.RingOfIntegers K} (ha : a ≠ 0)
    (w : InfinitePlace K) : realEmbeddingAt K w (a : K) ≠ 0 :=
  (map_ne_zero (realEmbeddingAt K w)).mpr
    (RingOfIntegers.coe_eq_zero_iff.not.mpr ha)
lemma irrational_realEmbeddingAt_of_ne {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {v w : InfinitePlace K} {x : K}
    (h : realEmbeddingAt K v x ≠ realEmbeddingAt K w x) :
    Irrational (realEmbeddingAt K v x) := by
  rintro ⟨q, hq⟩
  apply h
  have hx : x = (q : K) := (realEmbeddingAt K v).injective (by simpa using hq.symm)
  rw [hx, map_ratCast, map_ratCast]
lemma realEmbeddingAt_injective {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] : Function.Injective (realEmbeddingAt K) := by
  intro v w h
  calc
    v = InfinitePlace.mk v.embedding := (InfinitePlace.mk_embedding v).symm
    _ = InfinitePlace.mk w.embedding := by
      congr 1
      apply RingHom.ext
      intro x
      calc
        v.embedding x = ((realEmbeddingAt K v x : ℝ) : ℂ) :=
          (embedding_of_isReal_apply (NumberField.IsTotallyReal.isReal v) x).symm
        _ = ((realEmbeddingAt K w x : ℝ) : ℂ) :=
          congrArg Complex.ofReal (RingHom.congr_fun h x)
        _ = w.embedding x :=
          embedding_of_isReal_apply (NumberField.IsTotallyReal.isReal w) x
    _ = w := InfinitePlace.mk_embedding w
lemma apply_eq_realEmbeddingAt_of_mk_eq {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {φ : K →+* ℂ} {w : InfinitePlace K}
    (h : InfinitePlace.mk φ = w) (x : K) : φ x = (realEmbeddingAt K w x : ℂ) := by
  have hmk : InfinitePlace.mk φ = InfinitePlace.mk w.embedding :=
    h.trans (InfinitePlace.mk_embedding w).symm
  have heq : φ = w.embedding := by
    rcases InfinitePlace.mk_eq_iff.mp hmk with hφ | hφ
    · exact hφ
    · calc
        φ = ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) :=
          (ComplexEmbedding.involutive_conjugate K φ).symm
        _ = ComplexEmbedding.conjugate w.embedding := congrArg _ hφ
        _ = w.embedding := ComplexEmbedding.isReal_iff.mp
          (InfinitePlace.isReal_iff.mp (NumberField.IsTotallyReal.isReal w))
  calc
    φ x = w.embedding x := RingHom.congr_fun heq x
    _ = (realEmbeddingAt K w x : ℂ) :=
      (InfinitePlace.embedding_of_isReal_apply
        (NumberField.IsTotallyReal.isReal w) x).symm
theorem mk_realEmbeddingAt {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (w : InfinitePlace K) :
    InfinitePlace.mk (Complex.ofRealHom.comp (realEmbeddingAt K w)) = w := by
  calc
    _ = InfinitePlace.mk w.embedding := by
      congr 1
      apply RingHom.ext
      intro x
      exact InfinitePlace.embedding_of_isReal_apply
        (NumberField.IsTotallyReal.isReal w) x
    _ = w := InfinitePlace.mk_embedding w
structure RealQuadraticFieldData (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] where
  finrank_eq_two : Module.finrank ℚ K = 2
  place : InfinitePlace K
variable {K : Type*} [Field K] [NumberField K]
theorem sq_eq_trace_mul_sub_norm (hfin : Module.finrank ℚ K = 2) (β : K) :
    β ^ 2 = (Algebra.trace ℚ K β : K) * β - (Algebra.norm ℚ β : K) := by
  simpa only [eq_ratCast] using
    DegreeTwoAlgebra.sq_eq_trace_mul_sub_norm_of_basis ℚ K
      (DegreeTwoAlgebra.basisFinTwo ℚ K hfin) β
theorem map_sq_eq_trace_mul_sub_norm (hfin : Module.finrank ℚ K = 2) (f : K →+* ℝ) (β : K) :
    f β ^ 2 = (Algebra.trace ℚ K β : ℝ) * f β - (Algebra.norm ℚ β : ℝ) := by
  have h := congrArg f (sq_eq_trace_mul_sub_norm hfin β)
  simpa only [map_pow, map_mul, map_sub, map_ratCast] using h
namespace RealQuadraticFieldData
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
lemma discr_fundamental (F : RealQuadraticFieldData K) :
    IsFundamentalDiscriminant (NumberField.discr K) :=
  isFundamentalDiscriminant_numberField_discr F.finrank_eq_two
lemma discr_pos (_F : RealQuadraticFieldData K) : 0 < NumberField.discr K := by
  have hsign := NumberField.sign_discr K
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero] at hsign
  norm_num at hsign
  exact hsign
lemma card_infinitePlace_eq_two (F : RealQuadraticFieldData K) :
    Fintype.card (InfinitePlace K) = 2 := by
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.IsTotallyReal.nrComplexPlaces_eq_zero]
  rw [← NumberField.IsTotallyReal.finrank K, F.finrank_eq_two]
lemma exists_ne_place (F : RealQuadraticFieldData K) : ∃ w : InfinitePlace K, w ≠ F.place := by
  have h : 1 < Fintype.card (InfinitePlace K) := by rw [F.card_infinitePlace_eq_two]; omega
  exact Fintype.exists_ne_of_one_lt_card h F.place
noncomputable def otherPlace (F : RealQuadraticFieldData K) : InfinitePlace K :=
  Classical.choose F.exists_ne_place
lemma otherPlace_ne_place (F : RealQuadraticFieldData K) : F.otherPlace ≠ F.place :=
  Classical.choose_spec F.exists_ne_place
lemma eq_place_or_eq (F : RealQuadraticFieldData K) {w₂ : InfinitePlace K} (hw₂ : w₂ ≠ F.place)
    (w : InfinitePlace K) : w = F.place ∨ w = w₂ := by
  classical
  by_cases hw : w = F.place
  · exact Or.inl hw
  · right
    by_contra hw'
    have hcard : ({F.place, w₂, w} : Finset (InfinitePlace K)).card = 3 := by
      rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_pair (Ne.symm hw')]
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        exact not_or_intro (Ne.symm hw₂) (Ne.symm hw)
    have hle := Finset.card_le_univ ({F.place, w₂, w} : Finset (InfinitePlace K))
    rw [hcard, F.card_infinitePlace_eq_two] at hle
    omega
lemma eq_place_or_eq_otherPlace (F : RealQuadraticFieldData K) (w : InfinitePlace K) :
    w = F.place ∨ w = F.otherPlace :=
  F.eq_place_or_eq F.otherPlace_ne_place w
lemma apply_eq_realEmbeddingAt_otherPlace (F : RealQuadraticFieldData K) {φ : K →+* ℂ}
    (hφ : ∃ z : K, φ z ≠ (realEmbeddingAt K F.place z : ℂ)) (x : K) :
    φ x = (realEmbeddingAt K F.otherPlace x : ℂ) := by
  rcases F.eq_place_or_eq_otherPlace (InfinitePlace.mk φ) with hplace | hother
  · obtain ⟨z, hz⟩ := hφ
    exact (hz (apply_eq_realEmbeddingAt_of_mk_eq hplace z)).elim
  · exact apply_eq_realEmbeddingAt_of_mk_eq hother x
private def complexEmbeddingAt (w : InfinitePlace K) : K →ₐ[ℚ] ℂ :=
  (Complex.ofRealHom.comp (realEmbeddingAt K w)).toRatAlgHom
private lemma complexEmbeddingAt_ne {v w : InfinitePlace K} (h : v ≠ w) :
    complexEmbeddingAt v ≠ complexEmbeddingAt w := by
  intro heq
  apply h
  apply realEmbeddingAt_injective
  ext x
  apply Complex.ofReal_injective
  exact DFunLike.congr_fun heq x
private lemma univ_complexEmbeddings [DecidableEq (K →ₐ[ℚ] ℂ)]
    (F : RealQuadraticFieldData K) {w₂ : InfinitePlace K}
    (hw₂ : w₂ ≠ F.place) :
    (Finset.univ : Finset (K →ₐ[ℚ] ℂ)) =
      {complexEmbeddingAt F.place, complexEmbeddingAt w₂} := by
  classical
  symm
  apply Finset.eq_univ_iff_forall.mpr
  intro σ
  rcases F.eq_place_or_eq hw₂ (InfinitePlace.mk σ.toRingHom) with h | h
  · have heq : σ = complexEmbeddingAt F.place := by
      ext x
      exact apply_eq_realEmbeddingAt_of_mk_eq h x
    simp [heq]
  · have heq : σ = complexEmbeddingAt w₂ := by
      ext x
      exact apply_eq_realEmbeddingAt_of_mk_eq h x
    simp [heq]
theorem add_eq_and_mul_eq_realEmbeddingAt (F : RealQuadraticFieldData K)
    {w₂ : InfinitePlace K} (hw₂ : w₂ ≠ F.place) {β : K} :
    realEmbeddingAt K F.place β + realEmbeddingAt K w₂ β =
        ((Algebra.trace ℚ K β : ℚ) : ℝ) ∧
      realEmbeddingAt K F.place β * realEmbeddingAt K w₂ β =
        ((Algebra.norm ℚ β : ℚ) : ℝ) := by
  classical
  have hne := complexEmbeddingAt_ne hw₂.symm
  constructor
  · apply Complex.ofReal_injective
    have h := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := β)
    rw [F.univ_complexEmbeddings hw₂, Finset.sum_pair hne] at h
    simpa only [complexEmbeddingAt, RingHom.toRatAlgHom_apply, RingHom.comp_apply,
      Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_ratCast,
      eq_ratCast] using h.symm
  · apply Complex.ofReal_injective
    have h := Algebra.norm_eq_prod_embeddings ℚ ℂ β
    rw [F.univ_complexEmbeddings hw₂, Finset.prod_pair hne] at h
    simpa only [complexEmbeddingAt, RingHom.toRatAlgHom_apply, RingHom.comp_apply,
      Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_ratCast,
      eq_ratCast] using h.symm
theorem add_realEmbeddingAt_eq_trace (F : RealQuadraticFieldData K)
    {w₂ : InfinitePlace K} (hw₂ : w₂ ≠ F.place) {β : K} :
    realEmbeddingAt K F.place β + realEmbeddingAt K w₂ β =
      ((Algebra.trace ℚ K β : ℚ) : ℝ) :=
  (F.add_eq_and_mul_eq_realEmbeddingAt hw₂).1
theorem mul_realEmbeddingAt_eq_norm (F : RealQuadraticFieldData K)
    {w₂ : InfinitePlace K} (hw₂ : w₂ ≠ F.place) {β : K} :
    realEmbeddingAt K F.place β * realEmbeddingAt K w₂ β =
      ((Algebra.norm ℚ β : ℚ) : ℝ) :=
  (F.add_eq_and_mul_eq_realEmbeddingAt hw₂).2
theorem sub_sq_realEmbeddingAt_eq (F : RealQuadraticFieldData K)
    {w₂ : InfinitePlace K} (hw₂ : w₂ ≠ F.place) {β : K} :
    (realEmbeddingAt K F.place β - realEmbeddingAt K w₂ β) ^ 2 =
      ((Algebra.trace ℚ K β : ℚ) : ℝ) ^ 2 - 4 * ((Algebra.norm ℚ β : ℚ) : ℝ) := by
  rw [← F.add_realEmbeddingAt_eq_trace hw₂, ← F.mul_realEmbeddingAt_eq_norm hw₂]
  ring
theorem add_realEmbeddingAt_otherPlace_eq_trace (F : RealQuadraticFieldData K) (β : K) :
    realEmbeddingAt K F.place β + realEmbeddingAt K F.otherPlace β =
      ((Algebra.trace ℚ K β : ℚ) : ℝ) :=
  F.add_realEmbeddingAt_eq_trace F.otherPlace_ne_place
theorem mul_realEmbeddingAt_otherPlace_eq_norm (F : RealQuadraticFieldData K) (β : K) :
    realEmbeddingAt K F.place β * realEmbeddingAt K F.otherPlace β =
      ((Algebra.norm ℚ β : ℚ) : ℝ) :=
  F.mul_realEmbeddingAt_eq_norm F.otherPlace_ne_place
theorem trace_sub_realEmbeddings (F : RealQuadraticFieldData K) (α : K) :
    realEmbeddingAt K F.place ((Algebra.trace ℚ K α : K) - α) =
        realEmbeddingAt K F.otherPlace α ∧
      realEmbeddingAt K F.otherPlace ((Algebra.trace ℚ K α : K) - α) =
        realEmbeddingAt K F.place α := by
  have h := F.add_realEmbeddingAt_otherPlace_eq_trace α
  constructor <;> simp only [map_sub, map_ratCast] <;> linarith
theorem sub_sq_realEmbeddingAt_otherPlace_eq (F : RealQuadraticFieldData K) (β : K) :
    (realEmbeddingAt K F.place β - realEmbeddingAt K F.otherPlace β) ^ 2 =
      ((Algebra.trace ℚ K β : ℚ) : ℝ) ^ 2 - 4 * ((Algebra.norm ℚ β : ℚ) : ℝ) :=
  F.sub_sq_realEmbeddingAt_eq F.otherPlace_ne_place
def IsTotallyPositive (F : RealQuadraticFieldData K) (c : K) : Prop :=
  0 < realEmbeddingAt K F.place c ∧ 0 < realEmbeddingAt K F.otherPlace c
theorem IsTotallyPositive.mk {F : RealQuadraticFieldData K} {c : K}
    (hplace : 0 < realEmbeddingAt K F.place c)
    (hother : 0 < realEmbeddingAt K F.otherPlace c) : F.IsTotallyPositive c :=
  ⟨hplace, hother⟩
theorem IsTotallyPositive.place_pos {F : RealQuadraticFieldData K} {c : K}
    (hc : F.IsTotallyPositive c) : 0 < realEmbeddingAt K F.place c :=
  hc.1
theorem IsTotallyPositive.otherPlace_pos {F : RealQuadraticFieldData K} {c : K}
    (hc : F.IsTotallyPositive c) : 0 < realEmbeddingAt K F.otherPlace c :=
  hc.2
theorem IsTotallyPositive.ne_zero {F : RealQuadraticFieldData K} {c : K}
    (hc : F.IsTotallyPositive c) : c ≠ 0 := by
  intro h
  have hc' := hc.place_pos
  rw [h, map_zero] at hc'
  exact (lt_irrefl 0 hc')
theorem IsTotallyPositive.mul {F : RealQuadraticFieldData K} {a b : K}
    (ha : F.IsTotallyPositive a) (hb : F.IsTotallyPositive b) :
    F.IsTotallyPositive (a * b) := by
  apply IsTotallyPositive.mk
  · rw [map_mul]; exact mul_pos ha.place_pos hb.place_pos
  · rw [map_mul]; exact mul_pos ha.otherPlace_pos hb.otherPlace_pos
theorem IsTotallyPositive.inv {F : RealQuadraticFieldData K} {c : K}
    (hc : F.IsTotallyPositive c) : F.IsTotallyPositive c⁻¹ := by
  exact ⟨by simpa only [map_inv₀] using inv_pos.mpr hc.place_pos,
    by simpa only [map_inv₀] using inv_pos.mpr hc.otherPlace_pos⟩
theorem IsTotallyPositive.trace_sub {F : RealQuadraticFieldData K} {c : K}
    (hc : F.IsTotallyPositive c) :
    F.IsTotallyPositive ((Algebra.trace ℚ K c : K) - c) := by
  exact ⟨(F.trace_sub_realEmbeddings c).1 ▸ hc.otherPlace_pos,
    (F.trace_sub_realEmbeddings c).2 ▸ hc.place_pos⟩
theorem norm_trace_sub (F : RealQuadraticFieldData K) (α : K) :
    Algebra.norm ℚ ((Algebra.trace ℚ K α : K) - α) = Algebra.norm ℚ α := by
  let δ : K := (Algebra.trace ℚ K α : K) - α
  obtain ⟨hplace, hother⟩ := F.trace_sub_realEmbeddings α
  have hn := F.mul_realEmbeddingAt_otherPlace_eq_norm δ
  rw [hplace, hother, mul_comm, F.mul_realEmbeddingAt_otherPlace_eq_norm α] at hn
  exact_mod_cast hn.symm
end RealQuadraticFieldData
theorem liesOver_realEmbeddingAt {K H : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Field H] [Algebra K H]
    (ψ : H →+* ℂ) (w : InfinitePlace K)
    (hψ : ∀ a : K, ψ (algebraMap K H a) = (realEmbeddingAt K w a : ℂ)) :
    (InfinitePlace.mk ψ).LiesOver w := by
  have hcomp : ψ.comp (algebraMap K H) =
      Complex.ofRealHom.comp (realEmbeddingAt K w) := RingHom.ext hψ
  have hcomap : (InfinitePlace.mk ψ).comap (algebraMap K H) = w := by
    rw [InfinitePlace.comap_mk, hcomp, mk_realEmbeddingAt]
  exact ⟨congrArg Subtype.val hcomap⟩
theorem mapped_liesOver_otherPlace {K H : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Field H] [Algebra K H]
    (F : RealQuadraticFieldData K) (τ : ℂ ≃ₐ[ℚ] ℂ)
    (hτ : ∃ a : K, τ (realEmbeddingAt K F.place a : ℂ) ≠
      (realEmbeddingAt K F.place a : ℂ))
    (ψ : H →+* ℂ)
    (hψ : ∀ a : K, ψ (algebraMap K H a) = (realEmbeddingAt K F.place a : ℂ)) :
    (InfinitePlace.mk (τ.toRingEquiv.toRingHom.comp ψ)).LiesOver F.otherPlace := by
  have hmove : ∃ a : K,
      (τ.toRingEquiv.toRingHom.comp
        (Complex.ofRealHom.comp (realEmbeddingAt K F.place))) a ≠
          (realEmbeddingAt K F.place a : ℂ) := by
    obtain ⟨a, ha⟩ := hτ
    refine ⟨a, ?_⟩
    change τ (realEmbeddingAt K F.place a : ℂ) ≠ _
    exact ha
  apply liesOver_realEmbeddingAt _ F.otherPlace
  intro a
  change τ (ψ (algebraMap K H a)) = _
  rw [hψ]
  exact F.apply_eq_realEmbeddingAt_otherPlace hmove a
end SIC
end
end

section
noncomputable section
namespace SIC
open NumberField NumberField.InfinitePlace
def IsFundamentalPositiveNormUnit
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (w : InfinitePlace K) (epsilon : (NumberField.RingOfIntegers K)ˣ) : Prop :=
  Algebra.norm ℚ (epsilon : K) = 1 ∧
    1 < realEmbeddingAt K w (epsilon : K) ∧
    ∀ u : (NumberField.RingOfIntegers K)ˣ,
      Algebra.norm ℚ (u : K) = 1 →
      1 < realEmbeddingAt K w (u : K) →
      realEmbeddingAt K w (epsilon : K) ≤ realEmbeddingAt K w (u : K)
lemma IsFundamentalPositiveNormUnit.norm_eq_one
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {w : InfinitePlace K} {epsilon : (NumberField.RingOfIntegers K)ˣ}
    (h : IsFundamentalPositiveNormUnit w epsilon) :
    Algebra.norm ℚ (epsilon : K) = 1 :=
  h.1
lemma IsFundamentalPositiveNormUnit.one_lt
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {w : InfinitePlace K} {epsilon : (NumberField.RingOfIntegers K)ˣ}
    (h : IsFundamentalPositiveNormUnit w epsilon) :
    1 < realEmbeddingAt K w (epsilon : K) :=
  h.2.1
lemma IsFundamentalPositiveNormUnit.minimal
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {w : InfinitePlace K} {epsilon : (NumberField.RingOfIntegers K)ˣ}
    (h : IsFundamentalPositiveNormUnit w epsilon)
    (u : (NumberField.RingOfIntegers K)ˣ) (hnorm : Algebra.norm ℚ (u : K) = 1)
    (hone : 1 < realEmbeddingAt K w (u : K)) :
    realEmbeddingAt K w (epsilon : K) ≤ realEmbeddingAt K w (u : K) :=
  h.2.2 u hnorm hone
structure RealQuadraticUnitData (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] extends RealQuadraticFieldData K where
  epsilon : (NumberField.RingOfIntegers K)ˣ
  epsilon_isFundamental : IsFundamentalPositiveNormUnit place epsilon
lemma RealQuadraticUnitData.discr_fundamental
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (T : RealQuadraticUnitData K) : IsFundamentalDiscriminant (NumberField.discr K) :=
  T.toRealQuadraticFieldData.discr_fundamental
namespace RealQuadraticFieldData
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
lemma unitRank_eq_one (F : RealQuadraticFieldData K) : NumberField.Units.rank K = 1 := by
  rw [NumberField.Units.rank, F.card_infinitePlace_eq_two]
noncomputable def fundIndex (F : RealQuadraticFieldData K) :
    Fin (NumberField.Units.rank K) :=
  ⟨0, by rw [F.unitRank_eq_one]; omega⟩
noncomputable def rawFundamentalUnit (F : RealQuadraticFieldData K) :
    (NumberField.RingOfIntegers K)ˣ :=
  NumberField.Units.fundSystem K F.fundIndex
lemma rawFundamentalUnit_not_mem_torsion (F : RealQuadraticFieldData K) :
    F.rawFundamentalUnit ∉ NumberField.Units.torsion K := by
  intro htor
  have hzero : Additive.ofMul
      (QuotientGroup.mk F.rawFundamentalUnit :
        (NumberField.RingOfIntegers K)ˣ ⧸ NumberField.Units.torsion K) = 0 := by
    rw [ofMul_eq_zero, QuotientGroup.eq_one_iff]
    exact htor
  change Additive.ofMul
      (QuotientGroup.mk (NumberField.Units.fundSystem K F.fundIndex)) = 0 at hzero
  rw [NumberField.Units.fundSystem_mk] at hzero
  let _ : Module ℤ
      (Additive ((NumberField.RingOfIntegers K)ˣ ⧸ NumberField.Units.torsion K)) :=
    AddCommGroup.toIntModule
      (Additive ((NumberField.RingOfIntegers K)ˣ ⧸ NumberField.Units.torsion K))
  have hrepr := congrArg
    (fun v => (NumberField.Units.basisModTorsion K).repr v F.fundIndex) hzero
  simp at hrepr
lemma unit_eq_one_or_neg_one_of_mem_torsion (F : RealQuadraticFieldData K)
    (u : (NumberField.RingOfIntegers K)ˣ) (hu : u ∈ NumberField.Units.torsion K) :
    u = 1 ∨ u = -1 := by
  have hw := NumberField.IsTotallyReal.isReal F.place
  have hplace : F.place (u : K) = 1 := (NumberField.Units.mem_torsion K).mp hu F.place
  have hnorm := norm_embedding_of_isReal hw (u : K)
  rw [hplace] at hnorm
  have habs : |realEmbeddingAt K F.place (u : K)| = 1 := by
    simpa [realEmbeddingAt, Real.norm_eq_abs] using hnorm
  rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp habs with hvalue | hvalue
  · left
    apply NumberField.Units.coe_injective K
    apply (realEmbeddingAt K F.place).injective
    simpa using hvalue
  · right
    apply NumberField.Units.coe_injective K
    apply (realEmbeddingAt K F.place).injective
    simpa using hvalue
lemma exists_eq_torsion_mul_rawFundamentalUnit_zpow (F : RealQuadraticFieldData K)
    (x : (NumberField.RingOfIntegers K)ˣ) :
    ∃ (ζ : (NumberField.RingOfIntegers K)ˣ) (k : ℤ),
      ζ ∈ NumberField.Units.torsion K ∧ x = ζ * F.rawFundamentalUnit ^ k := by
  classical
  obtain ⟨⟨ζ, exponent⟩, hx, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  refine ⟨ζ, exponent F.fundIndex, ζ.property, ?_⟩
  rw [hx]
  congr 1
  rw [Finset.prod_eq_single F.fundIndex]
  · rfl
  · intro i _ hi
    exfalso
    apply hi
    apply Fin.ext
    change i.val = 0
    have hilower : 0 ≤ i.val := Nat.zero_le _
    have hiupper : i.val < 1 := by simpa [F.unitRank_eq_one] using i.isLt
    omega
  · simp
lemma exists_eq_rawFundamentalUnit_zpow_or_neg (F : RealQuadraticFieldData K)
    (x : (NumberField.RingOfIntegers K)ˣ) :
    ∃ k : ℤ, x = F.rawFundamentalUnit ^ k ∨ x = -(F.rawFundamentalUnit ^ k) := by
  obtain ⟨ζ, k, hζ, hx⟩ := F.exists_eq_torsion_mul_rawFundamentalUnit_zpow x
  rcases F.unit_eq_one_or_neg_one_of_mem_torsion ζ hζ with rfl | rfl
  · exact ⟨k, Or.inl (by simpa using hx)⟩
  · exact ⟨k, Or.inr (by simpa using hx)⟩
end RealQuadraticFieldData
namespace RealQuadraticUnitData
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
lemma discr_pos (T : RealQuadraticUnitData K) : 0 < NumberField.discr K :=
  T.toRealQuadraticFieldData.discr_pos
noncomputable def epsilonReal (T : RealQuadraticUnitData K) : ℝ :=
  realEmbeddingAt K T.place (T.epsilon : K)
lemma epsilon_norm_eq_one (T : RealQuadraticUnitData K) :
    Algebra.norm ℚ (T.epsilon : K) = 1 :=
  T.epsilon_isFundamental.norm_eq_one
lemma one_lt_epsilonReal (T : RealQuadraticUnitData K) : 1 < T.epsilonReal :=
  T.epsilon_isFundamental.one_lt
lemma epsilonReal_pos (T : RealQuadraticUnitData K) : 0 < T.epsilonReal :=
  lt_trans Real.zero_lt_one T.one_lt_epsilonReal
lemma one_lt_epsilonReal_pow (T : RealQuadraticUnitData K) (j : ℕ+) :
    1 < T.epsilonReal ^ (j : ℕ) :=
  one_lt_pow₀ T.one_lt_epsilonReal (ne_of_gt j.property)
lemma epsilonReal_pow_pos (T : RealQuadraticUnitData K) (j : ℕ+) :
    0 < T.epsilonReal ^ (j : ℕ) :=
  lt_trans Real.zero_lt_one (T.one_lt_epsilonReal_pow j)
lemma exists_eq_epsilon_pow (T : RealQuadraticUnitData K)
    (u : (NumberField.RingOfIntegers K)ˣ)
    (hu_norm : Algebra.norm ℚ (u : K) = 1)
    (hu_one : 1 < realEmbeddingAt K T.place (u : K)) :
    ∃ j : ℕ+, u = T.epsilon ^ (j : ℕ) := by
  obtain ⟨n, hn_lower, hn_upper⟩ :=
    exists_nat_pow_near (le_of_lt hu_one) T.one_lt_epsilonReal
  let v : (NumberField.RingOfIntegers K)ˣ := u * T.epsilon ^ (-(n : ℤ))
  have hv_coe : (v : K) = (u : K) * (T.epsilon : K) ^ (-(n : ℤ)) := by
    dsimp [v]
    rw [map_mul, NumberField.Units.coe_zpow]
  have hv_real : realEmbeddingAt K T.place (v : K) =
      realEmbeddingAt K T.place (u : K) * T.epsilonReal ^ (-(n : ℤ)) := by
    rw [hv_coe, map_mul, map_zpow₀]
    rfl
  have hepsilon_pow_pos : 0 < T.epsilonReal ^ n := pow_pos T.epsilonReal_pos n
  have hv_lower : 1 ≤ realEmbeddingAt K T.place (v : K) := by
    rw [hv_real, zpow_neg, zpow_natCast]
    apply (le_div_iff₀ hepsilon_pow_pos).2
    simpa using hn_lower
  have hv_upper : realEmbeddingAt K T.place (v : K) < T.epsilonReal := by
    rw [hv_real, zpow_neg, zpow_natCast]
    apply (div_lt_iff₀ hepsilon_pow_pos).2
    simpa [pow_succ, mul_comm] using hn_upper
  have hv_norm : Algebra.norm ℚ (v : K) = 1 := by
    rw [hv_coe, map_mul, Algebra.norm_zpow, hu_norm, T.epsilon_norm_eq_one]
    simp
  have hv_not_one_lt : ¬1 < realEmbeddingAt K T.place (v : K) := by
    intro hv_one
    exact (not_le_of_gt hv_upper)
      (T.epsilon_isFundamental.minimal v hv_norm hv_one)
  have hv_eq_one : realEmbeddingAt K T.place (v : K) = 1 :=
    le_antisymm (le_of_not_gt hv_not_one_lt) hv_lower
  have hu_real : realEmbeddingAt K T.place (u : K) = T.epsilonReal ^ n := by
    rw [hv_real, zpow_neg, zpow_natCast] at hv_eq_one
    exact (mul_inv_eq_one₀ (ne_of_gt hepsilon_pow_pos)).mp hv_eq_one
  have hu_eq : u = T.epsilon ^ n := by
    apply NumberField.Units.coe_injective K
    apply (realEmbeddingAt K T.place).injective
    calc
      realEmbeddingAt K T.place (u : K) = T.epsilonReal ^ n := hu_real
      _ = realEmbeddingAt K T.place ((T.epsilon : K) ^ n) := by
        rw [map_pow]
        rfl
      _ = realEmbeddingAt K T.place
          ((T.epsilon ^ n : (NumberField.RingOfIntegers K)ˣ) : K) := by
        rw [NumberField.Units.coe_pow]
  have hn_pos : 0 < n := by
    by_contra hn
    have hn_zero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp at hu_real
    linarith
  exact ⟨⟨n, hn_pos⟩, hu_eq⟩
noncomputable def dimensionValue (T : RealQuadraticUnitData K) (j : ℕ+) : ℝ :=
  T.epsilonReal ^ (j : ℕ) + (T.epsilonReal ^ (j : ℕ))⁻¹ + 1
lemma three_lt_dimensionValue (T : RealQuadraticUnitData K) (j : ℕ+) :
    3 < T.dimensionValue j := by
  let x := T.epsilonReal ^ (j : ℕ)
  have hx : 1 < x := T.one_lt_epsilonReal_pow j
  have hxne : x ≠ 0 := ne_of_gt (lt_trans Real.zero_lt_one hx)
  have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ hxne
  have hsquare : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hx))
  rw [dimensionValue]
  change 3 < x + x⁻¹ + 1
  nlinarith
def IsConductorSequenceValue (T : RealQuadraticUnitData K) (j f : ℕ+) : Prop :=
  ((f : ℕ) : ℝ) * Real.sqrt (NumberField.discr K) =
    T.epsilonReal ^ (j : ℕ) - (T.epsilonReal ^ (j : ℕ))⁻¹
def IsDimensionTowerValue (T : RealQuadraticUnitData K) (j : ℕ+) (d : ℕ) : Prop :=
  (d : ℝ) = T.dimensionValue j
lemma IsConductorSequenceValue.unique {T : RealQuadraticUnitData K} {j f g : ℕ+}
    (hf : T.IsConductorSequenceValue j f) (hg : T.IsConductorSequenceValue j g) : f = g := by
  have hsqrt : 0 < Real.sqrt (NumberField.discr K) := by
    exact Real.sqrt_pos.2 (by exact_mod_cast T.discr_pos)
  change ((f : ℕ) : ℝ) * Real.sqrt (NumberField.discr K) =
    T.epsilonReal ^ (j : ℕ) - (T.epsilonReal ^ (j : ℕ))⁻¹ at hf
  change ((g : ℕ) : ℝ) * Real.sqrt (NumberField.discr K) =
    T.epsilonReal ^ (j : ℕ) - (T.epsilonReal ^ (j : ℕ))⁻¹ at hg
  have hreal : (((f : ℕ) : ℝ)) = (g : ℕ) := by nlinarith [hf, hg]
  have hnat : (f : ℕ) = (g : ℕ) := by exact_mod_cast hreal
  exact Subtype.ext hnat
lemma IsDimensionTowerValue.unique {T : RealQuadraticUnitData K} {j : ℕ+} {d e : ℕ}
    (hd : T.IsDimensionTowerValue j d) (he : T.IsDimensionTowerValue j e) : d = e := by
  change (d : ℝ) = T.dimensionValue j at hd
  change (e : ℝ) = T.dimensionValue j at he
  exact_mod_cast hd.trans he.symm
lemma IsDimensionTowerValue.three_lt {T : RealQuadraticUnitData K} {j : ℕ+} {d : ℕ}
    (hd : T.IsDimensionTowerValue j d) : 3 < d := by
  have hreal : (3 : ℝ) < d := by
    rw [hd]
    exact T.three_lt_dimensionValue j
  exact_mod_cast hreal
structure RankOneLevel (T : RealQuadraticUnitData K) (d : ℕ) where
  j : ℕ+
  f : ℕ+
  conductor_spec : T.IsConductorSequenceValue j f
  dimension_spec : T.IsDimensionTowerValue j d
lemma RankOneLevel.three_lt {T : RealQuadraticUnitData K} {d : ℕ} (L : T.RankOneLevel d) :
    3 < d :=
  L.dimension_spec.three_lt
end RealQuadraticUnitData
end SIC
end
end

section
noncomputable section
open scoped NumberField Matrix
open scoped MatrixGroups
namespace SIC
namespace RealQuadraticUnitData
open Module NumberField
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
noncomputable def integralBasisFinTwo (T : RealQuadraticUnitData K) :
    Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers K) :=
  DegreeTwoAlgebra.basisFinTwo ℤ (NumberField.RingOfIntegers K) (by
    rw [NumberField.RingOfIntegers.rank, T.finrank_eq_two])
def powerPair (T : RealQuadraticUnitData K) (j : ℕ) :
    Fin 2 → NumberField.RingOfIntegers K :=
  ![1, (T.epsilon ^ j : (NumberField.RingOfIntegers K)ˣ)]
noncomputable def powerPairMatrix (T : RealQuadraticUnitData K) (j : ℕ) :
    (Matrix (Fin 2) (Fin 2) ℤ) :=
  T.integralBasisFinTwo.toMatrix (T.powerPair j)
noncomputable def conductorNat (T : RealQuadraticUnitData K) (j : ℕ) : ℕ :=
  Int.natAbs (T.powerPairMatrix j).det
lemma powerPair_discr (T : RealQuadraticUnitData K) (j : ℕ) :
    Algebra.discr ℤ (T.powerPair j) =
      (T.conductorNat j : ℤ) ^ 2 * NumberField.discr K := by
  let b := T.integralBasisFinTwo
  calc
    Algebra.discr ℤ (T.powerPair j) = Algebra.discr ℤ
        (b ᵥ* (b.toMatrix (T.powerPair j)).map
          (algebraMap ℤ (NumberField.RingOfIntegers K))) := by
      rw [Basis.toMatrix_map_vecMul]
    _ = (b.toMatrix (T.powerPair j)).det ^ 2 * Algebra.discr ℤ b :=
      Algebra.discr_of_matrix_vecMul b (b.toMatrix (T.powerPair j))
    _ = (T.conductorNat j : ℤ) ^ 2 * NumberField.discr K := by
      rw [NumberField.discr_eq_discr K b]
      simp only [conductorNat, powerPairMatrix, Int.natCast_natAbs, sq_abs]
      rfl
lemma powerPair_discr_cast (T : RealQuadraticUnitData K) (j : ℕ) :
    (Algebra.discr ℤ (T.powerPair j) : ℚ) =
      Algebra.discr ℚ ![(1 : K), (T.epsilon : K) ^ j] := by
  have hmatrix : (Algebra.traceMatrix ℤ (T.powerPair j)).map (algebraMap ℤ ℚ) =
      Algebra.traceMatrix ℚ ![(1 : K), (T.epsilon : K) ^ j] := by
    ext i k
    simp only [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    change ((Algebra.trace ℤ (NumberField.RingOfIntegers K)
      (T.powerPair j i * T.powerPair j k) : ℤ) : ℚ) = _
    rw [Algebra.coe_trace_int]
    fin_cases i <;> fin_cases k <;> simp [powerPair]
  rw [Algebra.discr_def, Algebra.discr_def, ← hmatrix]
  change algebraMap ℤ ℚ (Matrix.det (Algebra.traceMatrix ℤ (T.powerPair j))) = _
  rw [RingHom.map_det]
  congr 1
lemma sq_eq_trace_mul_sub_norm (T : RealQuadraticUnitData K) (x : K) :
    x ^ 2 = algebraMap ℚ K (Algebra.trace ℚ K x) * x -
      algebraMap ℚ K (Algebra.norm ℚ x) := by
  exact DegreeTwoAlgebra.sq_eq_trace_mul_sub_norm_of_basis ℚ K
    (DegreeTwoAlgebra.basisFinTwo ℚ K T.finrank_eq_two) x
lemma trace_eq_embedding_add_inv (T : RealQuadraticUnitData K) (x : K)
    (hnorm : Algebra.norm ℚ x = 1) :
    (Algebra.trace ℚ K x : ℝ) =
      realEmbeddingAt K T.place x + (realEmbeddingAt K T.place x)⁻¹ := by
  have hx : x ≠ 0 := Algebra.norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have h := congrArg (realEmbeddingAt K T.place) (T.sq_eq_trace_mul_sub_norm x)
  simp only [map_sub, map_mul, map_pow] at h
  have hcast (q : ℚ) : realEmbeddingAt K T.place (algebraMap ℚ K q) = (q : ℝ) := by
    change realEmbeddingAt K T.place (q : K) = (q : ℝ)
    exact map_ratCast (realEmbeddingAt K T.place) q
  simp_rw [hcast] at h
  rw [hnorm] at h
  norm_num at h
  have hxreal : realEmbeddingAt K T.place x ≠ 0 := by
    intro hzero
    apply hx
    exact (realEmbeddingAt K T.place).injective (by simpa using hzero)
  have htx : (Algebra.trace ℚ K x : ℝ) * realEmbeddingAt K T.place x =
      (realEmbeddingAt K T.place x) ^ 2 + 1 := by
    nlinarith [h]
  calc
    (Algebra.trace ℚ K x : ℝ) =
        ((Algebra.trace ℚ K x : ℝ) * realEmbeddingAt K T.place x) *
          (realEmbeddingAt K T.place x)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hxreal, mul_one]
    _ = ((realEmbeddingAt K T.place x) ^ 2 + 1) *
          (realEmbeddingAt K T.place x)⁻¹ := by rw [htx]
    _ = realEmbeddingAt K T.place x + (realEmbeddingAt K T.place x)⁻¹ := by
      field_simp
lemma pair_discr_eq_embedding_sub_inv_sq (T : RealQuadraticUnitData K) (x : K)
    (hnorm : Algebra.norm ℚ x = 1) :
    ((Algebra.discr ℚ ![(1 : K), x] : ℚ) : ℝ) =
      (realEmbeddingAt K T.place x - (realEmbeddingAt K T.place x)⁻¹) ^ 2 := by
  have hx : x ≠ 0 := Algebra.norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have htrace := T.trace_eq_embedding_add_inv x hnorm
  have hone : Algebra.trace ℚ K 1 = 2 := by
    simpa only [map_one, T.finrank_eq_two, nsmul_eq_mul, Nat.cast_ofNat, mul_one] using
      (Algebra.trace_algebraMap (R := ℚ) (S := K) 1)
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  change (((Algebra.trace ℚ K ((1 : K) * 1) * Algebra.trace ℚ K (x * x) -
    Algebra.trace ℚ K ((1 : K) * x) * Algebra.trace ℚ K (x * 1)) : ℚ) : ℝ) = _
  have hsquare := congrArg (Algebra.trace ℚ K) (T.sq_eq_trace_mul_sub_norm x)
  simp only [map_sub] at hsquare
  rw [← Algebra.smul_def] at hsquare
  simp only [map_smul, Algebra.trace_algebraMap, T.finrank_eq_two, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, hnorm] at hsquare
  rw [one_mul, mul_one, ← pow_two, hsquare, hone]
  norm_num
  rw [htrace]
  have hxreal : realEmbeddingAt K T.place x ≠ 0 := by
    intro hzero
    apply hx
    exact (realEmbeddingAt K T.place).injective (by simpa using hzero)
  field_simp
  ring
lemma epsilon_pow_norm_eq_one (T : RealQuadraticUnitData K) (j : ℕ) :
    Algebra.norm ℚ ((T.epsilon : K) ^ j) = 1 := by
  rw [map_pow, T.epsilon_norm_eq_one, one_pow]
lemma conductorNat_sq_mul_discr_eq (T : RealQuadraticUnitData K) (j : ℕ) :
    (T.conductorNat j : ℝ) ^ 2 * (NumberField.discr K : ℝ) =
      (T.epsilonReal ^ j - (T.epsilonReal ^ j)⁻¹) ^ 2 := by
  let x : K := (T.epsilon : K) ^ j
  have hz := congrArg (fun z : ℤ ↦ (z : ℝ)) (T.powerPair_discr j)
  norm_num at hz
  have hcast : (Algebra.discr ℤ (T.powerPair j) : ℝ) =
      ((Algebra.discr ℚ ![(1 : K), x] : ℚ) : ℝ) := by
    change (Algebra.discr ℤ (T.powerPair j) : ℝ) =
      ((Algebra.discr ℚ ![(1 : K), (T.epsilon : K) ^ j] : ℚ) : ℝ)
    exact_mod_cast T.powerPair_discr_cast j
  calc
    (T.conductorNat j : ℝ) ^ 2 * (NumberField.discr K : ℝ) =
        (Algebra.discr ℤ (T.powerPair j) : ℝ) := hz.symm
    _ = ((Algebra.discr ℚ ![(1 : K), x] : ℚ) : ℝ) := hcast
    _ = (realEmbeddingAt K T.place x - (realEmbeddingAt K T.place x)⁻¹) ^ 2 :=
      T.pair_discr_eq_embedding_sub_inv_sq x (T.epsilon_pow_norm_eq_one j)
    _ = (T.epsilonReal ^ j - (T.epsilonReal ^ j)⁻¹) ^ 2 := by
      simp [x, epsilonReal, map_pow]
lemma conductorNat_pos (T : RealQuadraticUnitData K) (j : ℕ+) :
    0 < T.conductorNat (j : ℕ) := by
  have hx : 1 < T.epsilonReal ^ (j : ℕ) := T.one_lt_epsilonReal_pow j
  have hinv : (T.epsilonReal ^ (j : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hdiff : 0 < T.epsilonReal ^ (j : ℕ) - (T.epsilonReal ^ (j : ℕ))⁻¹ := by
    linarith
  have hsquare := T.conductorNat_sq_mul_discr_eq (j : ℕ)
  by_contra hpos
  have hzero : T.conductorNat (j : ℕ) = 0 := Nat.eq_zero_of_not_pos hpos
  rw [hzero] at hsquare
  norm_num at hsquare
  nlinarith [sq_pos_of_pos hdiff]
noncomputable def canonicalConductor (T : RealQuadraticUnitData K) (j : ℕ+) : ℕ+ :=
  ⟨T.conductorNat (j : ℕ), T.conductorNat_pos j⟩
lemma canonicalConductor_spec (T : RealQuadraticUnitData K) (j : ℕ+) :
    T.IsConductorSequenceValue j (T.canonicalConductor j) := by
  have hΔnonneg : (0 : ℝ) ≤ NumberField.discr K := by
    exact_mod_cast (le_of_lt T.discr_pos)
  have hsqrt_sq : Real.sqrt (NumberField.discr K) ^ 2 =
      (NumberField.discr K : ℝ) := Real.sq_sqrt hΔnonneg
  have hsquares :
      (((T.canonicalConductor j : ℕ) : ℝ) * Real.sqrt (NumberField.discr K)) ^ 2 =
        (T.epsilonReal ^ (j : ℕ) - (T.epsilonReal ^ (j : ℕ))⁻¹) ^ 2 := by
    rw [mul_pow, hsqrt_sq]
    exact T.conductorNat_sq_mul_discr_eq (j : ℕ)
  have hleft : 0 <
      ((T.canonicalConductor j : ℕ) : ℝ) * Real.sqrt (NumberField.discr K) := by
    apply mul_pos
    · exact_mod_cast (T.canonicalConductor j).property
    · exact Real.sqrt_pos.2 (by exact_mod_cast T.discr_pos)
  have hx : 1 < T.epsilonReal ^ (j : ℕ) := T.one_lt_epsilonReal_pow j
  have hinv : (T.epsilonReal ^ (j : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hright : 0 <
      T.epsilonReal ^ (j : ℕ) - (T.epsilonReal ^ (j : ℕ))⁻¹ := by
    linarith
  change (((T.canonicalConductor j : ℕ) : ℝ) * Real.sqrt (NumberField.discr K) = _)
  nlinarith
noncomputable def dimensionInt (T : RealQuadraticUnitData K) (j : ℕ) : ℤ :=
  Algebra.trace ℤ (NumberField.RingOfIntegers K)
      ((T.epsilon ^ j : (NumberField.RingOfIntegers K)ˣ) :
        NumberField.RingOfIntegers K) + 1
lemma dimensionInt_cast_eq_dimensionValue (T : RealQuadraticUnitData K) (j : ℕ+) :
    (T.dimensionInt (j : ℕ) : ℝ) = T.dimensionValue j := by
  let u : NumberField.RingOfIntegers K :=
    ((T.epsilon ^ (j : ℕ) : (NumberField.RingOfIntegers K)ˣ) :
      NumberField.RingOfIntegers K)
  let x : K := (T.epsilon : K) ^ (j : ℕ)
  have htrace := T.trace_eq_embedding_add_inv x
    (T.epsilon_pow_norm_eq_one (j : ℕ))
  have hcoe : ((Algebra.trace ℤ (NumberField.RingOfIntegers K) u : ℤ) : ℚ) =
      Algebra.trace ℚ K x := by
    simpa [u, x, NumberField.Units.coe_pow] using Algebra.coe_trace_int u
  have hcoeReal := congrArg (fun q : ℚ ↦ (q : ℝ)) hcoe
  norm_num at hcoeReal
  calc
    (T.dimensionInt (j : ℕ) : ℝ) =
        (Algebra.trace ℤ (NumberField.RingOfIntegers K) u : ℝ) + 1 := by
      simp [dimensionInt, u]
    _ = (Algebra.trace ℚ K x : ℝ) + 1 := by rw [hcoeReal]
    _ = realEmbeddingAt K T.place x + (realEmbeddingAt K T.place x)⁻¹ + 1 := by
      rw [htrace]
    _ = T.dimensionValue j := by
      simp [dimensionValue, x, epsilonReal, map_pow]
lemma dimensionInt_gt_three (T : RealQuadraticUnitData K) (j : ℕ+) :
    3 < T.dimensionInt (j : ℕ) := by
  have hreal : (3 : ℝ) < T.dimensionInt (j : ℕ) := by
    rw [T.dimensionInt_cast_eq_dimensionValue j]
    exact T.three_lt_dimensionValue j
  exact_mod_cast hreal
noncomputable def canonicalDimension (T : RealQuadraticUnitData K) (j : ℕ+) : ℕ :=
  (T.dimensionInt (j : ℕ)).toNat
lemma canonicalDimension_coe_int (T : RealQuadraticUnitData K) (j : ℕ+) :
    (T.canonicalDimension j : ℤ) = T.dimensionInt (j : ℕ) :=
  Int.toNat_of_nonneg
    (le_of_lt (lt_trans (by norm_num) (T.dimensionInt_gt_three j)))
lemma canonicalDimension_spec (T : RealQuadraticUnitData K) (j : ℕ+) :
    T.IsDimensionTowerValue j (T.canonicalDimension j) := by
  have hcastReal := congrArg (fun z : ℤ ↦ (z : ℝ)) (T.canonicalDimension_coe_int j)
  change ((T.canonicalDimension j : ℕ) : ℝ) = T.dimensionValue j
  rw [← T.dimensionInt_cast_eq_dimensionValue j]
  norm_num at hcastReal ⊢
  exact hcastReal
noncomputable def canonicalRankOneLevel (T : RealQuadraticUnitData K) (j : ℕ+) :
    T.RankOneLevel (T.canonicalDimension j) where
  j := j
  f := T.canonicalConductor j
  conductor_spec := T.canonicalConductor_spec j
  dimension_spec := T.canonicalDimension_spec j
private lemma rankOneRadicand_eq_of_towerEquations (d f : ℕ) (Δ₀ : ℤ) (u : ℝ)
    (hΔ₀ : 0 ≤ Δ₀) (hu : 0 < u) (hdim : (d : ℝ) = u + u⁻¹ + 1)
    (hconductor : (f : ℝ) * Real.sqrt Δ₀ = u - u⁻¹) :
    ((d : ℤ) + 1) * ((d : ℤ) - 3) = (f : ℤ) ^ 2 * Δ₀ := by
  have humul : u * u⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hu)
  have hsum : (d : ℝ) - 1 = u + u⁻¹ := by linarith
  have hsqrt : Real.sqrt Δ₀ ^ 2 = (Δ₀ : ℝ) := Real.sq_sqrt (by exact_mod_cast hΔ₀)
  have hreal : (((d : ℤ) + 1) * ((d : ℤ) - 3) : ℝ) = (f : ℝ) ^ 2 * (Δ₀ : ℝ) := by
    calc
      (((d : ℤ) + 1) * ((d : ℤ) - 3) : ℝ) = ((d : ℝ) - 1) ^ 2 - 4 := by push_cast; ring
      _ = (u + u⁻¹) ^ 2 - 4 := by rw [hsum]
      _ = (u - u⁻¹) ^ 2 := by nlinarith [humul]
      _ = ((f : ℝ) * Real.sqrt Δ₀) ^ 2 := by rw [hconductor]
      _ = (f : ℝ) ^ 2 * (Δ₀ : ℝ) := by rw [mul_pow, hsqrt]
  exact_mod_cast hreal
lemma RankOneLevel.radicand_eq {d : ℕ} {T : RealQuadraticUnitData K} (L : T.RankOneLevel d) :
    ((d : ℤ) + 1) * ((d : ℤ) - 3) = ((L.f : ℕ) : ℤ) ^ 2 * NumberField.discr K :=
  rankOneRadicand_eq_of_towerEquations d (L.f : ℕ) (NumberField.discr K)
    (T.epsilonReal ^ (L.j : ℕ)) (le_of_lt T.discr_pos) (T.epsilonReal_pow_pos L.j)
    L.dimension_spec L.conductor_spec
theorem canonicalConductor_sq_mul_discr (T : RealQuadraticUnitData K) (j : ℕ+) :
    ((T.canonicalConductor j : ℕ) : ℤ) ^ 2 * NumberField.discr K =
      ((T.canonicalDimension j : ℤ) - 3) * ((T.canonicalDimension j : ℤ) + 1) := by
  have h := (T.canonicalRankOneLevel j).radicand_eq
  simp only [canonicalRankOneLevel] at h
  linarith [h]
end RealQuadraticUnitData
end SIC
end
end

section
noncomputable section
namespace SIC
theorem norm_eq_mod_of_sub_mem_span {R : Type*} [CommRing R] [Algebra ℤ R]
    [Module.Free ℤ R] [Module.Finite ℤ R] (n : ℕ) (x y : R)
    (h : x - y ∈ Ideal.span {(n : R)}) :
    (Algebra.norm ℤ x : ZMod n) = (Algebra.norm ℤ y : ZMod n) := by
  have hmod : (inferInstance : Module ℤ R) = Algebra.toModule := Subsingleton.elim _ _
  have hfree : @Module.Free ℤ R _ _ Algebra.toModule := by
    rw [← hmod]
    infer_instance
  have hfinite : @Module.Finite ℤ R _ _ Algebra.toModule := by
    rw [← hmod]
    infer_instance
  let _ : Module ℤ R := Algebra.toModule
  have : Module.Free ℤ R := hfree
  have : Module.Finite ℤ R := hfinite
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
  have hbase : (Algebra.lmul ℤ R x).baseChange (ZMod n) =
      (Algebra.lmul ℤ R y).baseChange (ZMod n) := by
    ext t
    simp only [Algebra.coe_lmul_eq_mul, TensorProduct.AlgebraTensorModule.curry_apply,
      TensorProduct.curry_apply, LinearMap.coe_restrictScalars, LinearMap.baseChange_tmul,
      LinearMap.mul_apply_apply]
    rw [← sub_eq_zero, ← TensorProduct.tmul_sub]
    have hdiff : x * t - y * t = (n : ℤ) • (z * t) := by
      rw [← sub_mul, hz]
      simp [mul_assoc, mul_comm, mul_left_comm]
    rw [hdiff]
    have hbalance : (1 : ZMod n) ⊗ₜ[ℤ] ((n : ℤ) • (z * t)) =
        ((n : ℤ) • (1 : ZMod n)) ⊗ₜ[ℤ] (z * t) := by
      exact (TensorProduct.CompatibleSMul.int (R := ℤ) (M := ZMod n) (P := R)).smul_tmul
        (n : ℤ) (1 : ZMod n) (z * t) |>.symm
    rw [hbalance]
    have hnzero : (n : ℤ) • (1 : ZMod n) = 0 := by
      simp [zsmul_eq_mul]
    rw [hnzero, TensorProduct.zero_tmul]
  have hdet := congrArg LinearMap.det hbase
  rw [LinearMap.det_baseChange, LinearMap.det_baseChange] at hdet
  simpa [Algebra.norm_apply, algebraMap_int_eq] using hdet
variable {K : Type*} [Field K] [NumberField K] {E : Type*} [Field E] [NumberField E]
  [Algebra K E]
private lemma prod_neg_iff_odd {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i) < 0 ↔ Odd (s.filter fun i ↦ f i < 0).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.filter_insert]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hprod : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
      rcases lt_or_gt_of_ne hfa with hneg | hpos
      · rw [ite_eq_left hneg, Finset.card_insert_of_notMem
          (fun h ↦ ha (Finset.mem_filter.mp h).1), Nat.odd_add_one, ← ih hfs]
        constructor
        · intro h hn
          nlinarith
        · intro h
          exact mul_neg_of_neg_of_pos hneg (lt_of_le_of_ne (not_lt.mp h) hprod.symm)
      · rw [ite_eq_right (not_lt_of_ge hpos.le), ← ih hfs]
        constructor
        · intro h
          exact ((mul_neg_iff.mp h).resolve_right fun z ↦
            (not_lt_of_ge hpos.le) z.1).2
        · exact mul_neg_of_pos_of_neg hpos
private abbrev complexify {F : Type*} [Field F] (τ : F →+* ℝ) : F →+* ℂ :=
  Complex.ofRealHom.comp τ
open scoped Classical in
private def embeddingsAbove {F L : Type*} [Field F] [Field L] [NumberField L]
    [Algebra F L] (τ : F →+* ℝ) : Finset (L →+* ℂ) :=
  Finset.univ.filter fun σ ↦ σ.comp (algebraMap F L) = complexify τ
private lemma mem_embeddingsAbove {F L : Type*} [Field F] [Field L] [NumberField L]
    [Algebra F L] {τ : F →+* ℝ} {σ : L →+* ℂ} :
    σ ∈ embeddingsAbove τ ↔ σ.comp (algebraMap F L) = complexify τ := by
  classical
  simp [embeddingsAbove]
private lemma conjugate_mem_embeddingsAbove {F L : Type*} [Field F] [Field L]
    [NumberField L] [Algebra F L] {τ : F →+* ℝ} {σ : L →+* ℂ}
    (hσ : σ ∈ embeddingsAbove τ) :
    NumberField.ComplexEmbedding.conjugate σ ∈ embeddingsAbove τ := by
  rw [mem_embeddingsAbove] at hσ ⊢
  ext x
  have hx := RingHom.congr_fun hσ x
  simp only [RingHom.coe_comp, Function.comp_apply] at hx ⊢
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq, hx]
  exact Complex.conj_ofReal _
private lemma complexify_norm_eq_prod {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] (τ : F →+* ℝ) (β : L) :
    complexify τ (Algebra.norm F β) = ∏ σ ∈ embeddingsAbove τ, σ β := by
  classical
  let _ : Algebra F ℂ := (complexify τ).toAlgebra
  change algebraMap F ℂ (Algebra.norm F β) = _
  rw [Algebra.norm_eq_prod_embeddings F ℂ β]
  refine Finset.prod_bij' (fun σ _ ↦ (σ : L →+* ℂ))
    (fun σ hσ ↦ { toRingHom := σ, commutes' := fun x ↦ ?_ }) ?_ ?_ ?_ ?_ ?_
  · exact RingHom.congr_fun (mem_embeddingsAbove.mp hσ) x
  · intro σ _
    rw [mem_embeddingsAbove]
    ext x
    exact σ.commutes x
  · exact fun _ _ ↦ Finset.mem_univ _
  · intro σ _
    ext
    rfl
  · intro σ _
    rfl
  · intro σ _
    rfl
open scoped Classical in
private lemma prod_nonreal {F L : Type*} [Field F] [Field L] [NumberField L]
    [Algebra F L] (τ : F →+* ℝ) (β : L) (hβ : β ≠ 0) :
    ∏ σ ∈ (embeddingsAbove τ).filter
        (fun σ ↦ ¬NumberField.ComplexEmbedding.IsReal σ), σ β =
      ((∏ σ ∈ (embeddingsAbove τ).filter
        (fun σ ↦ ¬NumberField.ComplexEmbedding.IsReal σ), ‖σ β‖ : ℝ) : ℂ) := by
  classical
  let s := (embeddingsAbove (F := F) (L := L) τ).filter
    (fun σ ↦ ¬NumberField.ComplexEmbedding.IsReal σ)
  have hne : ∀ σ : L →+* ℂ, σ β ≠ 0 := fun σ ↦ (map_ne_zero σ).mpr hβ
  have hunit : ∏ σ ∈ s, σ β / (‖σ β‖ : ℂ) = 1 := by
    refine Finset.prod_involution
      (fun σ _ ↦ NumberField.ComplexEmbedding.conjugate σ) ?_ ?_ ?_ ?_
    · intro σ _
      rw [NumberField.ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj,
        div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hn : (‖σ β‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_ne_zero_iff.mpr (hne σ))
      push_cast
      field_simp
    · intro σ hσ _
      have hnreal := (Finset.mem_filter.mp hσ).2
      rwa [NumberField.ComplexEmbedding.isReal_iff] at hnreal
    · intro σ hσ
      have hs := Finset.mem_filter.mp hσ
      exact Finset.mem_filter.mpr
        ⟨conjugate_mem_embeddingsAbove hs.1, by
          simpa only [NumberField.ComplexEmbedding.isReal_conjugate_iff] using hs.2⟩
    · intro σ _
      exact NumberField.ComplexEmbedding.involutive_conjugate L σ
  rw [Finset.prod_div_distrib,
    div_eq_one_iff_eq (Finset.prod_ne_zero_iff.mpr fun σ _ ↦ by
      exact_mod_cast (norm_ne_zero_iff.mpr (hne σ)))] at hunit
  rw [hunit]
  push_cast
  rfl
private lemma complexify_isReal {F : Type*} [Field F] (ψ : F →+* ℝ) :
    NumberField.ComplexEmbedding.IsReal (complexify ψ) := by
  rw [NumberField.ComplexEmbedding.isReal_iff]
  ext x
  simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
open scoped Classical in
private lemma complexify_mem_real_embeddingsAbove {F L : Type*} [Field F] [Field L]
    [NumberField L] [Algebra F L] {τ : F →+* ℝ} {ψ : L →+* ℝ}
    (hψ : ψ.comp (algebraMap F L) = τ) :
    complexify ψ ∈ (embeddingsAbove τ).filter NumberField.ComplexEmbedding.IsReal := by
  classical
  refine Finset.mem_filter.mpr ⟨mem_embeddingsAbove.mpr ?_, complexify_isReal ψ⟩
  ext x
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [← hψ]
  rfl
omit [NumberField K] [NumberField E] [Algebra K E] in
private lemma realEmbedding_mem_above {F L : Type*} [Field F] [Field L] [NumberField L]
    [Algebra F L] {τ : F →+* ℝ} {σ : L →+* ℂ}
    (hreal : NumberField.ComplexEmbedding.IsReal σ) (habove : σ ∈ embeddingsAbove τ) :
    hreal.embedding.comp (algebraMap F L) = τ := by
  ext x
  apply Complex.ofReal_injective
  have hx := RingHom.congr_fun (mem_embeddingsAbove.mp habove) x
  simp only [RingHom.coe_comp, Function.comp_apply] at hx ⊢
  rw [NumberField.ComplexEmbedding.IsReal.coe_embedding_apply, hx]
  rfl
open scoped Classical in
private lemma prod_real {F L : Type*} [Field F] [Field L] [NumberField L]
    [Algebra F L] (τ : F →+* ℝ) (β : L) :
    ∏ σ ∈ (embeddingsAbove τ).filter NumberField.ComplexEmbedding.IsReal, σ β =
      ((∏ ψ ∈ Finset.univ.filter
        (fun ψ : L →+* ℝ ↦ ψ.comp (algebraMap F L) = τ), ψ β : ℝ) : ℂ) := by
  classical
  push_cast
  symm
  refine Finset.prod_bij' (fun ψ _ ↦ Complex.ofRealHom.comp ψ)
    (fun σ hσ ↦ (Finset.mem_filter.mp hσ).2.embedding) ?_ ?_ ?_ ?_ ?_
  · intro ψ hψ
    exact complexify_mem_real_embeddingsAbove (Finset.mem_filter.mp hψ).2
  · intro σ hσ
    have hs := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, realEmbedding_mem_above hs.2 hs.1⟩
  · intro ψ _
    ext x
    apply Complex.ofReal_injective
    rw [NumberField.ComplexEmbedding.IsReal.coe_embedding_apply]
    rfl
  · intro σ hσ
    ext x
    exact NumberField.ComplexEmbedding.IsReal.coe_embedding_apply
      (Finset.mem_filter.mp hσ).2 x
  · intro ψ _
    rfl
open scoped Classical in
private lemma realEmbedding_norm_factor (τ : K →+* ℝ) {β : E} (hβ : β ≠ 0) :
    ∃ p : ℝ, 0 < p ∧ τ (Algebra.norm K β) =
      (∏ ψ ∈ Finset.univ.filter
        (fun ψ : E →+* ℝ ↦ ψ.comp (algebraMap K E) = τ), ψ β) * p := by
  classical
  let p : ℝ := ∏ σ ∈ (embeddingsAbove τ).filter
    (fun σ ↦ ¬NumberField.ComplexEmbedding.IsReal σ), ‖σ β‖
  refine ⟨p, Finset.prod_pos fun σ _ ↦
    norm_pos_iff.mpr ((map_ne_zero σ).mpr hβ), ?_⟩
  apply Complex.ofReal_injective
  change complexify τ (Algebra.norm K β) = _
  rw [complexify_norm_eq_prod τ β,
    ← Finset.prod_filter_mul_prod_filter_not (embeddingsAbove τ)
      NumberField.ComplexEmbedding.IsReal,
    prod_real, prod_nonreal τ β hβ]
  simp only [p]
  exact (map_mul Complex.ofRealHom _ _).symm
open scoped Classical in
omit [NumberField K] in
private lemma card_negative_real_embeddings (τ : K →+* ℝ) (β : E) :
    Nat.card {ψ : E →+* ℝ // ψ.comp (algebraMap K E) = τ ∧ ψ β < 0} =
      ((Finset.univ.filter fun ψ : E →+* ℝ ↦
        ψ.comp (algebraMap K E) = τ).filter fun ψ ↦ ψ β < 0).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Finset.univ.filter fun ψ : E →+* ℝ ↦
    ψ.comp (algebraMap K E) = τ ∧ ψ β < 0).card = _
  rw [Finset.filter_filter]
theorem realEmbedding_norm_neg_iff_odd (τ : K →+* ℝ) {β : E} (hβ : β ≠ 0) :
    τ (Algebra.norm K β) < 0 ↔
      Odd (Nat.card {ψ : E →+* ℝ // ψ.comp (algebraMap K E) = τ ∧ ψ β < 0}) := by
  classical
  let r := Finset.univ.filter fun ψ : E →+* ℝ ↦ ψ.comp (algebraMap K E) = τ
  obtain ⟨p, hp, hfactor⟩ := realEmbedding_norm_factor τ hβ
  change τ (Algebra.norm K β) = (∏ ψ ∈ r, ψ β) * p at hfactor
  rw [hfactor, mul_neg_iff, prod_neg_iff_odd r (fun ψ ↦ ψ β)
    (fun ψ _ ↦ (map_ne_zero ψ).mpr hβ)]
  rw [card_negative_real_embeddings τ β]
  constructor
  · rintro (⟨_, hpneg⟩ | h)
    · exact absurd hpneg (not_lt_of_ge hp.le)
    · exact h.1
  · exact fun h ↦ Or.inr ⟨h, hp⟩
theorem norm_pos_of_forall_realEmbedding_pos {F : Type*} [Field F] [NumberField F]
    {x : F} (hx : x ≠ 0) (hreal : ∀ ψ : F →+* ℝ, 0 < ψ x) :
    0 < Algebra.norm ℚ x := by
  have hne : Algebra.norm ℚ x ≠ 0 :=
    (Algebra.norm_eq_zero_iff).not.mpr hx
  by_contra hpos
  have hneg : Algebra.norm ℚ x < 0 :=
    lt_of_le_of_ne (le_of_not_gt hpos) hne
  have hnegR : (algebraMap ℚ ℝ) (Algebra.norm ℚ x) < 0 := by
    change ((Algebra.norm ℚ x : ℚ) : ℝ) < 0
    exact_mod_cast hneg
  have hodd := (realEmbedding_norm_neg_iff_odd (K := ℚ) (E := F)
    (algebraMap ℚ ℝ) hx).mp hnegR
  have hempty : IsEmpty {ψ : F →+* ℝ //
      ψ.comp (algebraMap ℚ F) = algebraMap ℚ ℝ ∧ ψ x < 0} :=
    ⟨fun ⟨ψ, hψ⟩ => (not_lt_of_ge (hreal ψ).le) hψ.2⟩
  rw [Nat.card_of_isEmpty] at hodd
  exact Nat.not_odd_zero hodd
end SIC
end
end
