import Mathlib
import Conjectures.Erdos.P1083.Part011

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.RingTheory.Multiplicity.IdealGradedRing
noncomputable section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory CategoryTheory.Limits
open scoped ENNReal ZeroObject
open CategoryTheory
namespace Lech.IdealGraded
open Polynomial DirectSum
variable {R : Type*} [CommRing R] (I : Ideal R)
abbrev Ring := reesAlgebra I ⧸ shifted I
lemma scalar_mem_shifted {r : R} (hr : r ∈ I) :
    algebraMap R (reesAlgebra I) r ∈ shifted I := by
  intro i
  change (Polynomial.C r).coeff i ∈ I ^ (i + 1)
  by_cases hi : i = 0
  · subst i; simpa using hr
  · simp [Polynomial.coeff_C, hi]
noncomputable instance gradedAlgebra : Algebra (R ⧸ I) (Ring I) :=
  Ideal.Quotient.algebraQuotientOfLEComap (fun _ hr => scalar_mem_shifted I hr)
instance gradedTower : IsScalarTower R (R ⧸ I) (Ring I) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
abbrev quotientR : reesAlgebra I →ₗ[R] Ring I := (shifted I).mkQ.restrictScalars R
lemma quotientR_ker_homogeneous : (quotientR I).ker.IsHomogeneous (reesGrade I) := by
  rw [LinearMap.ker_restrictScalars, Submodule.ker_mkQ]
  exact shifted_homogeneous I
noncomputable instance imageGrading : Decomposition (Grading.imagePiece (reesGrade I) (quotientR I)) :=
  Grading.imageDecomposition (reesGrade I) (quotientR I)
    (shifted I).mkQ_surjective (quotientR_ker_homogeneous I)
def grade (i : ℕ) : Submodule (R ⧸ I) (Ring I) where
  toAddSubmonoid := (Grading.imagePiece (reesGrade I) (quotientR I) i).toAddSubmonoid
  smul_mem' a x hx := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    change r • x ∈ _
    exact (Grading.imagePiece (reesGrade I) (quotientR I) i).smul_mem r hx
noncomputable instance gradeDecomposition : Decomposition (grade I) where
  decompose' := decompose (Grading.imagePiece (reesGrade I) (quotientR I))
  left_inv := (decompose (Grading.imagePiece (reesGrade I) (quotientR I))).left_inv
  right_inv := (decompose (Grading.imagePiece (reesGrade I) (quotientR I))).right_inv
lemma monomial_mem_shifted_iff (i : ℕ) (x : ↥(I ^ i)) :
    monomial I i x ∈ shifted I ↔ (x : R) ∈ I ^ (i + 1) := by
  constructor
  · intro hx
    have h := hx i
    simpa using h
  · intro hx j
    change (Polynomial.monomial i (x : R)).coeff j ∈ I ^ (j + 1)
    by_cases hij : i = j
    · subst j; simpa using hx
    · simp [Polynomial.coeff_monomial, hij]
def toRingR (i : ℕ) : Piece I i →ₗ[R] Ring I :=
  (nextPower I i).liftQ ((quotientR I).comp (monomial I i)) (by
    intro x hx
    change Ideal.Quotient.mk (shifted I) (monomial I i x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((monomial_mem_shifted_iff I i x).mpr hx))
lemma toRingR_injective (i : ℕ) : Function.Injective (toRingR I i) := by
  rw [← LinearMap.ker_eq_bot, toRingR, Submodule.ker_liftQ_eq_bot]
  intro x hx
  change (x : R) ∈ I ^ (i + 1)
  apply (monomial_mem_shifted_iff I i x).mp
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx
lemma toRingR_mem (i : ℕ) (x : Piece I i) : toRingR I i x ∈ grade I i := by
  obtain ⟨x, rfl⟩ := (nextPower I i).mkQ_surjective x
  exact ⟨monomial I i x, ⟨x, rfl⟩, rfl⟩
def toPiece (i : ℕ) : Piece I i →ₗ[R ⧸ I] grade I i where
  toFun x := ⟨toRingR I i x, toRingR_mem I i x⟩
  map_add' x y := Subtype.ext ((toRingR I i).map_add x y)
  map_smul' a x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Subtype.ext
    change toRingR I i (r • x) = r • toRingR I i x
    exact (toRingR I i).map_smul r x
lemma toPiece_bijective (i : ℕ) : Function.Bijective (toPiece I i) := by
  constructor
  · intro x y h
    apply toRingR_injective I i
    exact congrArg Subtype.val h
  · rintro ⟨_, p, ⟨x, rfl⟩, rfl⟩
    exact ⟨(nextPower I i).mkQ x, rfl⟩
noncomputable def pieceEquiv (i : ℕ) : Piece I i ≃ₗ[R ⧸ I] grade I i :=
  LinearEquiv.ofBijective (toPiece I i) (toPiece_bijective I i)
instance gradeFinite [IsNoetherianRing R] (i : ℕ) : Module.Finite (R ⧸ I) (grade I i) :=
  Module.Finite.of_surjective (toPiece I i) (toPiece_bijective I i).2
lemma grade_mul {i j : ℕ} {x y : Ring I} (hx : x ∈ grade I i) (hy : y ∈ grade I j) :
    x * y ∈ grade I (i + j) := by
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hx
  obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hy
  let c : ↥(I ^ (i + j)) := ⟨(a : R) * (b : R), by
    rw [pow_add]; exact Ideal.mul_mem_mul a.property b.property⟩
  refine ⟨monomial I (i + j) c, ⟨c, rfl⟩, ?_⟩
  change Ideal.Quotient.mk (shifted I) (monomial I (i + j) c) =
    Ideal.Quotient.mk (shifted I) (monomial I i a) *
      Ideal.Quotient.mk (shifted I) (monomial I j b)
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  exact (Polynomial.monomial_mul_monomial _ _ _ _).symm
lemma exists_generators [IsNoetherianRing R] :
    ∃ (n : ℕ) (x : Fin n → Ring I),
      Algebra.adjoin (R ⧸ I) (Set.range x) = ⊤ ∧ ∀ j, x j ∈ grade I 1 := by
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian I)
  have hamem (j : Fin n) : a j ∈ I ^ 1 := by
    rw [pow_one, ← ha]
    exact Submodule.subset_span (Set.mem_range_self j)
  let u : Fin n → reesAlgebra I := fun j => monomial I 1 ⟨a j, hamem j⟩
  have hupoly : Algebra.adjoin R (Set.range (fun j => Polynomial.monomial 1 (a j))) =
      reesAlgebra I := by
    rw [← adjoin_monomial_eq_reesAlgebra, ← ha, Submodule.map_span, Algebra.adjoin_span,
      ← Set.range_comp]
    rfl
  have hu : Algebra.adjoin R (Set.range u) = ⊤ := by
    apply Subalgebra.map_injective (f := (reesAlgebra I).val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, ← Set.range_comp]
    change Algebra.adjoin R (Set.range (fun j => Polynomial.monomial 1 (a j))) = _
    rw [hupoly]
    exact (Subalgebra.range_val _).symm
  let q := Ideal.Quotient.mkₐ R (shifted I)
  let x : Fin n → Ring I := fun j => q (u j)
  have hxR : Algebra.adjoin R (Set.range x) = ⊤ := by
    have h := congrArg (Subalgebra.map q) hu
    rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top,
      (AlgHom.range_eq_top q).mpr Ideal.Quotient.mk_surjective] at h
    exact h
  have hx : Algebra.adjoin (R ⧸ I) (Set.range x) = ⊤ := by
    apply Subalgebra.restrictScalars_injective R
    rw [Algebra.Subalgebra.restrictScalars_adjoin, hxR, sup_top_eq, Subalgebra.restrictScalars_top]
  refine ⟨n, x, hx, ?_⟩
  intro j
  exact ⟨u j, ⟨⟨a j, hamem j⟩, rfl⟩, rfl⟩
end Lech.IdealGraded
namespace Lech.Grading
open SetLike MvPolynomial
variable {S B ι : Type*} [CommRing S] [CommRing B] [Algebra S B]
  (G : ℕ → Submodule S B) [GradedAlgebra G] (x : ι → B)
lemma aeval_mem (hx : ∀ i, x i ∈ G 1) {n : ℕ}
    {p : MvPolynomial ι S} (hp : p ∈ homogeneousSubmodule ι S n) :
    aeval x p ∈ G n := by
  classical
  rw [p.as_sum]
  rw [map_sum]
  apply Submodule.sum_mem
  intro d hd
  rw [aeval_monomial, ← Algebra.smul_def]
  apply Submodule.smul_mem
  have hn : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd)
  rw [← hn]
  change (∏ i ∈ d.support, x i ^ d i) ∈ G (∑ i ∈ d.support, d i)
  simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using
    (SetLike.prod_pow_mem_graded G (fun _ : ι => 1) x d
      (F := d.support) (fun i _ => hx i))
local instance ddLocal187x153z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
def polynomialMap (hx : ∀ i, x i ∈ G 1) : homogeneousSubmodule ι S →+*ᵍ G where
  toRingHom := (aeval x).toRingHom
  map_mem := aeval_mem G x hx
lemma polynomialMap_surjective (hx : ∀ i, x i ∈ G 1)
    (hgen : Algebra.adjoin S (Set.range x) = ⊤) :
    Function.Surjective (polynomialMap G x hx) := by
  exact (AlgHom.range_eq_top (aeval x)).mp
    (by simpa only [MvPolynomial.aeval_range] using hgen)
end Lech.Grading
namespace Lech.IdealGraded
open Polynomial DirectSum
variable {R : Type*} [CommRing R] (I : Ideal R)
noncomputable instance gradeGradedAlgebra : GradedAlgebra (grade I) where
  toDecomposition := gradeDecomposition I
  one_mem := by
    refine ⟨1, ?_, map_one (Ideal.Quotient.mk (shifted I))⟩
    exact ⟨⟨1, by simp⟩, by apply Subtype.ext; change Polynomial.monomial 0 (1 : R) = 1; simp⟩
  mul_mem := fun _ _ _ _ hx hy => grade_mul I hx hy
variable {ι : Type*} (z : ι → R) (hz : Ideal.span (Set.range z) = I)
def generator (j : ι) : Ring I :=
  Ideal.Quotient.mk (shifted I) (monomial I 1 ⟨z j, by
    rw [pow_one, ← hz]; exact Ideal.subset_span (Set.mem_range_self j)⟩)
lemma generator_mem (j : ι) : generator I z hz j ∈ grade I 1 :=
  ⟨_,⟨_,rfl⟩,rfl⟩
lemma generator_adjoin : Algebra.adjoin (R ⧸ I) (Set.range (generator I z hz)) = ⊤ := by
  let u : ι → reesAlgebra I := fun j => monomial I 1 ⟨z j, by
    rw [pow_one, ← hz]; exact Ideal.subset_span (Set.mem_range_self j)⟩
  have hupoly : Algebra.adjoin R (Set.range (fun j => Polynomial.monomial 1 (z j))) =
      reesAlgebra I := by
    rw [← adjoin_monomial_eq_reesAlgebra, ← hz, Submodule.map_span, Algebra.adjoin_span,
      ← Set.range_comp]
    rfl
  have hu : Algebra.adjoin R (Set.range u) = ⊤ := by
    apply Subalgebra.map_injective (f := (reesAlgebra I).val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, ← Set.range_comp]
    change Algebra.adjoin R (Set.range (fun j => Polynomial.monomial 1 (z j))) = _
    rw [hupoly]
    exact (Subalgebra.range_val _).symm
  let q := Ideal.Quotient.mkₐ R (shifted I)
  have hxR : Algebra.adjoin R (Set.range (generator I z hz)) = ⊤ := by
    have h := congrArg (Subalgebra.map q) hu
    rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top,
      (AlgHom.range_eq_top q).mpr Ideal.Quotient.mk_surjective] at h
    exact h
  apply Subalgebra.restrictScalars_injective R
  rw [Algebra.Subalgebra.restrictScalars_adjoin, hxR, sup_top_eq, Subalgebra.restrictScalars_top]
local instance ddLocal187x200z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
def polynomialMap : MvPolynomial.homogeneousSubmodule ι (R ⧸ I) →+*ᵍ grade I :=
  Grading.polynomialMap (grade I) (generator I z hz) (generator_mem I z hz)
lemma polynomialMap_surjective : Function.Surjective (polynomialMap I z hz) :=
  Grading.polynomialMap_surjective _ _ _ (generator_adjoin I z hz)
end Lech.IdealGraded
namespace Lech.Grading
open MvPolynomial
variable (S : Type*) [CommRing S]
def MonomialIndex (h n : ℕ) := {d : Fin h →₀ ℕ // d.degree = n}
noncomputable def indexEquiv (h n : ℕ) : MonomialIndex h n ≃ Sym (Fin h) n :=
  (Sym.equivNatSum (Fin h) n).symm
noncomputable instance indexFintype (h n : ℕ) : Fintype (MonomialIndex h n) :=
  Fintype.ofEquiv (Sym (Fin h) n) (indexEquiv h n).symm
lemma index_card (h n : ℕ) : Fintype.card (MonomialIndex h n) = h.multichoose n :=
  (Fintype.card_congr (indexEquiv h n)).trans (Sym.card_sym_fin_eq_multichoose h n)
noncomputable def homogeneousEquiv (h n : ℕ) :
    homogeneousSubmodule (Fin h) S n ≃ₗ[S] (MonomialIndex h n → S) :=
  (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin h) S n)).trans
    ((AddMonoidAlgebra.supportedEquivFinsupp (R := S) (S := S) {d : Fin h →₀ ℕ | d.degree=n}).trans
      (Finsupp.linearEquivFunOnFinite S S (MonomialIndex h n)))
end Lech.Grading
end
end OAI
end

-- OAI.RingTheory.Multiplicity.SubalgebraStageFromBase
noncomputable section
namespace OAI
section
noncomputable section
open MvPowerSeries
open scoped Classical
open scoped TensorProduct
open IsLocalRing
open MvPowerSeries IsLocalRing
open scoped ENNReal
open scoped ENNReal TensorProduct Classical DirectSum
open TensorProduct
open scoped TensorProduct nonZeroDivisors
namespace Lech.PowerSeries
open MvPowerSeries
variable {σ R : Type*} [Fintype σ] [CommRing R]
lemma exists_positive {d : σ →₀ ℕ} (hd : d ≠ 0) : ∃ i, 0 < d i := by
  by_contra h
  push Not at h
  apply hd
  ext i
  exact Nat.eq_zero_of_le_zero (h i)
def pick (d : σ →₀ ℕ) : Option σ :=
  if h : d = 0 then none else some (Classical.choose (exists_positive h))
lemma pick_zero : pick (0 : σ →₀ ℕ) = none := by simp [pick]
lemma pick_positive {d : σ →₀ ℕ} {i : σ} (hi : pick d = some i) : 0 < d i := by
  classical
  by_cases hd : d = 0
  · subst d; simp [pick] at hi
  · have hc : Classical.choose (exists_positive hd) = i := by
      exact Option.some.inj (by simpa only [pick,dite_eq_right hd] using hi)
    rw [← hc]
    exact Classical.choose_spec (exists_positive hd)
lemma exists_pick {d : σ →₀ ℕ} (hd : d ≠ 0) : ∃ i, pick d = some i := by
  simp [pick,hd]
def divide (f : MvPowerSeries σ R) (i : σ) : MvPowerSeries σ R :=
  fun d => if pick (d + Finsupp.single i 1) = some i then coeff (d + Finsupp.single i 1) f else 0
lemma coeff_divide_X (f : MvPowerSeries σ R) (i : σ) (d : σ →₀ ℕ) :
    coeff d (divide f i * X i) = if pick d = some i then coeff d f else 0 := by
  classical
  rw [X,coeff_mul_monomial]
  by_cases hle : Finsupp.single i 1 ≤ d
  · rw [ite_eq_left hle]
    simp only [mul_one]
    change (if pick (d - Finsupp.single i 1 + Finsupp.single i 1) = some i then
      coeff (d - Finsupp.single i 1 + Finsupp.single i 1) f else 0) = _
    rw [tsub_add_cancel_of_le hle]
  · rw [ite_eq_right hle]
    have hp : pick d ≠ some i := by
      intro hc
      apply hle
      intro j
      by_cases hji : j = i
      · subst j; simpa using (Nat.succ_le_iff.mpr (pick_positive hc))
      · simp [hji]
    simp [hp]
lemma sum_divide_X (f : MvPowerSeries σ R) :
    ∑ i, divide f i * X i = f - C (constantCoeff f) := by
  classical
  ext d
  simp only [map_sum,coeff_divide_X,map_sub]
  by_cases hd : d = 0
  · subst d
    simp [pick_zero]
  · obtain ⟨i,hi⟩ := exists_pick hd
    rw [Finset.sum_eq_single i]
    · simp [hi,coeff_C,hd]
    · intro j _ hji
      simp [hi,Ne.symm hji]
    · simp
lemma variables_eq_ker_constantCoeff :
    Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) = RingHom.ker constantCoeff := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    simp
  · intro f hf
    have hc : constantCoeff f = 0 := hf
    have h := sum_divide_X f
    rw [hc,map_zero,sub_zero] at h
    rw [← h]
    exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i)))
variable {k : Type*} [Field k]
lemma maximalIdeal_eq_variables :
    IsLocalRing.maximalIdeal (MvPowerSeries σ k) =
      Ideal.span (Set.range (X : σ → MvPowerSeries σ k)) := by
  rw [variables_eq_ker_constantCoeff]
  ext f
  simp only [IsLocalRing.mem_maximalIdeal,RingHom.mem_ker,mem_nonunits_iff,isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero,not_not]
end Lech.PowerSeries
namespace Lech
noncomputable def dimension (A : Type*) [CommRing A] : ℕ :=
  (WithBot.unbotD 0 (ringKrullDim A)).toNat
noncomputable def colength (A : Type*) [CommRing A] [IsLocalRing A]
    (N : ℕ) : ℕ :=
  (Module.length A (A ⧸ (IsLocalRing.maximalIdeal A) ^ N)).toNat
theorem dimension_cast (A : Type*) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] : (dimension A : WithBot ℕ∞) = ringKrullDim A := by
  have hb := ringKrullDim_ne_bot (R := A)
  have ht := ringKrullDim_ne_top (R := A)
  unfold dimension
  generalize he : ringKrullDim A = d at *
  cases d with
  | bot => exact (hb rfl).elim
  | coe d =>
    simp only [WithBot.unbotD_coe]
    exact congrArg (fun x : ℕ∞ => (x : WithBot ℕ∞))
      (ENat.natCast_toNat (fun h => ht (by simp [h])))
theorem quotient_length_ne_top (A : Type*) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (N : ℕ) :
    Module.length A (A ⧸ (IsLocalRing.maximalIdeal A) ^ N) ≠ ⊤ := by
  by_cases hN : N = 0
  · subst N
    simp
  · let I := (IsLocalRing.maximalIdeal A) ^ N
    have hp : IsLocalRing.maximalIdeal A ∈ I.minimalPrimes := by
      rw [← Ideal.radical_minimalPrimes, Ideal.radical_pow _ hN,
        Ideal.IsPrime.radical inferInstance, Ideal.minimalPrimes_eq_subsingleton_self]
      exact Set.mem_singleton _
    let : IsArtinianRing (A ⧸ I) :=
      IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I hp
    rw [Module.length_eq_of_surjective (R := A ⧸ I)
      (by simpa only [Ideal.Quotient.algebraMap_eq] using
        (Ideal.Quotient.mk_surjective (I := I)))]
    exact Module.length_ne_top
theorem colength_cast (A : Type*) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (N : ℕ) :
    (colength A N : ℕ∞) = Module.length A (A ⧸ (IsLocalRing.maximalIdeal A)^N) :=
  ENat.natCast_toNat (quotient_length_ne_top A N)
end Lech
end
end
end OAI
end

-- OAI.RingTheory.Multiplicity.LechLengthLe
noncomputable section
namespace OAI.Lech.FrobeniusGrowth
variable {R : Type*} [CommRing R]
lemma quotient_power_length (I J : Ideal R) (n : ℕ) :
    Module.length (R ⧸ J) ((R ⧸ J) ⧸ (I.map (Ideal.Quotient.mk J)) ^ n) =
      Module.length R (R ⧸ (I ^ n ⊔ J)) := by
  rw [← Ideal.map_pow]
  have he := (DoubleQuot.quotQuotEquivQuotSupₐ R J (I ^ n)).toLinearEquiv.length_eq
  rw [sup_comm] at he
  have hlen := Module.length_eq_of_surjective (S := R) (R := R ⧸ J)
    (M := (R ⧸ J) ⧸ (I ^ n).map (Ideal.Quotient.mk J))
    (Ideal.Quotient.mk_surjective (I := J))
  exact hlen.symm.trans he
end OAI.Lech.FrobeniusGrowth
end

-- OAI.RingTheory.Multiplicity.SeparableOrderNormalizedLength
noncomputable section
noncomputable abbrev ddNumberBernoulli := bernoulli
namespace OAI
noncomputable section
open MvPowerSeries
open scoped Classical
open scoped TensorProduct
open IsLocalRing
open MvPowerSeries IsLocalRing
open scoped ENNReal
open scoped ENNReal TensorProduct Classical DirectSum
open TensorProduct
open scoped TensorProduct nonZeroDivisors
open scoped nonZeroDivisors
open scoped BigOperators
open scoped nonZeroDivisors TensorProduct
open scoped Classical Pointwise
open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex
open scoped ENNReal ZeroObject
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open HomologicalComplex HomologicalComplex.HomologySequence CategoryTheory.Abelian
namespace Lech.Grading
open DirectSum
variable {R M N ι : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [DecidableEq ι]
variable (G : ι → Submodule R M) [Decomposition G]
variable (f : M →ₗ[R] N)
end Lech.Grading
namespace Lech.Grading
open DirectSum
variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]
variable (G : ℕ → Submodule R M) (H : ℕ → Submodule R N)
  [Decomposition G] [Decomposition H]
def projection (i : ℕ) : M →ₗ[R] M :=
  (G i).subtype.comp ((DirectSum.component R ℕ (fun i => ↥(G i)) i).comp
    (decomposeLinearEquiv G).toLinearMap)
@[simp] lemma projection_apply (i : ℕ) (x : M) :
    projection G i x = (decompose G x i : M) := rfl
lemma proj_of_mem {i j : ℕ} {x : M} (hx : x ∈ G i) :
    projection G j x = if i = j then x else 0 := by
  by_cases hij : i = j
  · subst j
    simp [DirectSum.decompose_of_mem_same G hx]
  · simp [hij, DirectSum.decompose_of_mem_ne G hx hij]
variable (f : M →ₗ[R] N)
variable (hf : ∀ i, (G i).map f ≤ H (i + 1))
include hf
lemma projection_succ_comp (i : ℕ) :
    (projection H (i + 1)).comp f = f.comp (projection G i) := by
  apply DirectSum.decompose_lhom_ext G
  intro j
  apply LinearMap.ext
  intro x
  have hfx : f (x : M) ∈ H (j + 1) := hf j (Submodule.mem_map_of_mem x.property)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  rw [proj_of_mem H hfx, proj_of_mem G x.property]
  by_cases hi : j = i <;> simp [hi]
lemma projection_zero_comp : (projection H 0).comp f = 0 := by
  apply DirectSum.decompose_lhom_ext G
  intro j
  apply LinearMap.ext
  intro x
  have hfx : f (x : M) ∈ H (j + 1) := hf j (Submodule.mem_map_of_mem x.property)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply]
  rw [proj_of_mem H hfx]
  simp
lemma ker_homogeneous : f.ker.IsHomogeneous G := by
  intro i x hx
  change f (projection G i x) = 0
  rw [← LinearMap.comp_apply, ← projection_succ_comp G H f hf,
    LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
lemma range_homogeneous : f.range.IsHomogeneous H := by
  intro i y hy
  obtain ⟨x, rfl⟩ := hy
  cases i with
  | zero =>
      have h := DFunLike.congr_fun (projection_zero_comp G H f hf) x
      change projection H 0 (f x) ∈ f.range
      rw [show projection H 0 (f x) = 0 from h]
      exact f.range.zero_mem
  | succ i =>
      refine ⟨projection G i x, ?_⟩
      exact (DFunLike.congr_fun (projection_succ_comp G H f hf i) x).symm
def step (i : ℕ) : G i →ₗ[R] H (i + 1) :=
  (f.comp (G i).subtype).codRestrict _ fun x =>
    hf i (Submodule.mem_map_of_mem x.property)
omit [Decomposition G] [Decomposition H] in
@[simp] lemma step_apply (i : ℕ) (x : G i) :
    (step G H f hf i x : N) = f (x : M) := rfl
omit [Decomposition G] [Decomposition H] in
lemma step_ker (i : ℕ) : (step G H f hf i).ker = f.ker.comap (G i).subtype := by
  ext x
  simp [LinearMap.mem_ker, Subtype.ext_iff]
lemma step_range (i : ℕ) :
    (step G H f hf i).range = f.range.comap (H (i + 1)).subtype := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    change f x = (y : N) at hx
    refine ⟨decompose G x i, ?_⟩
    apply Subtype.ext
    change f (projection G i x) = (y : N)
    have he := DFunLike.congr_fun (projection_succ_comp G H f hf i) x
    rw [LinearMap.comp_apply, hx, proj_of_mem H y.property, ite_eq_left rfl] at he
    exact he.symm
end Lech.Grading
namespace Lech.Grading
open DirectSum Filter
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
variable (G : ℕ → Submodule K M) [Decomposition G]
lemma eventually_eq_bot [Module.Finite K M] : ∀ᶠ n in atTop, G n = ⊥ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := M)
  let t := s.biUnion (fun x => (decompose G x).support)
  refine Filter.eventually_atTop.mpr ⟨t.sup id + 1, fun n hn => ?_⟩
  have hp : projection G n = 0 := by
    apply (Submodule.linearMap_eq_zero_iff_of_span_eq_top _ hs).mpr
    intro x
    have hnot : n ∉ (decompose G x.val).support := by
      intro hx
      have hnt : n ∈ t := Finset.mem_biUnion.mpr ⟨x.val, x.property, hx⟩
      have ht := Finset.le_sup (f := id) hnt
      dsimp at ht
      omega
    have hz : decompose G x.val n = 0 := DFinsupp.notMem_support_iff.mp hnot
    exact congrArg (fun z : G n => (z : M)) hz
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  have he := DFunLike.congr_fun hp x
  simpa [proj_of_mem G hx] using he
omit [Decomposition G] in
lemma subPiece_finrank (P : Submodule K M) (i : ℕ) :
    Module.finrank K (subPiece G P i) = Module.finrank K (P.comap (G i).subtype) := by
  let e : subPiece G P i ≃ₗ[K] P.comap (G i).subtype :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq
variable {N : Type*} [AddCommGroup N] [Module K N]
omit [Decomposition G] in
lemma pieceMap_surjective (q : M →ₗ[K] N) (i : ℕ) :
    Function.Surjective (pieceMap G q i) := by
  rintro ⟨y, x, hx, hxy⟩
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
omit [Decomposition G] in
lemma pieceMap_ker (q : M →ₗ[K] N) (i : ℕ) :
    (pieceMap G q i).ker = q.ker.comap (G i).subtype := by
  ext x
  simp [LinearMap.mem_ker, Subtype.ext_iff]
lemma finrank_recurrence [∀ i, Module.Finite K (G i)]
    (f : M →ₗ[K] M) (hf : ∀ i, (G i).map f ≤ G (i + 1))
    (q : M →ₗ[K] N) (hq : q.ker = f.range) (i : ℕ) :
    Module.finrank K (G (i + 1)) + Module.finrank K (subPiece G f.ker i) =
      Module.finrank K (G i) + Module.finrank K (imagePiece G q (i + 1)) := by
  have h1 := (step G G f hf i).finrank_range_add_finrank_ker
  have h2 := (pieceMap G q (i + 1)).finrank_range_add_finrank_ker
  have he : Module.finrank K (pieceMap G q (i + 1)).range =
      Module.finrank K (imagePiece G q (i + 1)) := by
    rw [LinearMap.range_eq_top.mpr (pieceMap_surjective G q (i + 1))]
    simp
  rw [he, pieceMap_ker, hq, ← step_range G G f hf i] at h2
  rw [step_ker] at h1
  rw [subPiece_finrank]
  omega
end Lech.Grading
namespace Lech
open Polynomial Filter
open scoped BigOperators
noncomputable def sumPolynomial (p : ℚ[X]) : ℚ[X] :=
  ∑ j ∈ p.support, Polynomial.C (p.coeff j / (j + 1 : ℚ)) *
    (Polynomial.bernoulli (j + 1) - Polynomial.C (ddNumberBernoulli (j + 1)))
lemma sumPolynomial_eval (p : ℚ[X]) (n : ℕ) :
    (sumPolynomial p).eval (n : ℚ) = ∑ k ∈ Finset.range n, p.eval (k : ℚ) := by
  simp only [sumPolynomial, eval_finsetSum, eval_mul, eval_C, eval_sub]
  have h (j : ℕ) :
      Polynomial.eval (n : ℚ) (Polynomial.bernoulli (j + 1)) - ddNumberBernoulli (j + 1) =
        (j + 1 : ℚ) * ∑ k ∈ Finset.range n, (k : ℚ) ^ j :=
    (Polynomial.sum_range_pow_eq_bernoulli_sub n j).symm
  simp_rw [h]
  have hn (j : ℕ) : (j + 1 : ℚ) ≠ 0 := by positivity
  simp_rw [← mul_assoc, div_mul_cancel₀ _ (hn _), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  exact (Polynomial.eval_eq_sum (p := p) (x := (k : ℚ))).symm
def EventuallyPolynomial (f : ℕ → ℚ) : Prop :=
  ∃ p : ℚ[X], ∀ᶠ n in atTop, f n = p.eval (n : ℚ)
lemma eventuallyPolynomial_zero : EventuallyPolynomial (fun _ : ℕ => (0 : ℚ)) :=
  ⟨0, by simp⟩
lemma EventuallyPolynomial.add {f g : ℕ → ℚ}
    (hf : EventuallyPolynomial f) (hg : EventuallyPolynomial g) :
    EventuallyPolynomial (fun n => f n + g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, by filter_upwards [hp, hq] with n hn hm; simp [hn, hm]⟩
lemma EventuallyPolynomial.sub {f g : ℕ → ℚ}
    (hf : EventuallyPolynomial f) (hg : EventuallyPolynomial g) :
    EventuallyPolynomial (fun n => f n - g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, by filter_upwards [hp, hq] with n hn hm; simp [hn, hm]⟩
lemma EventuallyPolynomial.succ {f : ℕ → ℚ} (hf : EventuallyPolynomial f) :
    EventuallyPolynomial (fun n => f (n + 1)) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨p.comp (Polynomial.X + 1), ?_⟩
  have ht := (Filter.tendsto_add_atTop_nat 1).eventually hp
  filter_upwards [ht] with n hn
  simpa using hn
lemma EventuallyPolynomial.of_sub_succ {f : ℕ → ℚ}
    (hf : EventuallyPolynomial (fun n => f (n + 1) - f n)) :
    EventuallyPolynomial f := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hp
  let q := sumPolynomial p
  have hq (n : ℕ) : q.eval (n + 1 : ℚ) - q.eval (n : ℚ) = p.eval (n : ℚ) := by
    have he := sumPolynomial_eval p (n + 1)
    rw [Finset.sum_range_succ, ← sumPolynomial_eval p n] at he
    dsimp [q]
    push_cast at he
    linarith
  refine ⟨q + Polynomial.C (f N - q.eval (N : ℚ)), Filter.eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
      have hstep := hN n hn
      have hqstep := hq n
      simp only [eval_add, eval_C] at ih ⊢
      push_cast
      linarith
lemma EventuallyPolynomial.of_recurrence {f k c : ℕ → ℚ}
    (hk : EventuallyPolynomial k) (hc : EventuallyPolynomial c)
    (hrec : ∀ n, f (n + 1) + k n = f n + c (n + 1)) : EventuallyPolynomial f := by
  apply EventuallyPolynomial.of_sub_succ
  have h := hc.succ.sub hk
  have he : (fun n => f (n + 1) - f n) = (fun n => c (n + 1) - k n) := by
    funext n
    linarith [hrec n]
  rwa [he]
end Lech
namespace Lech
variable {K S M : Type*} [Field K] [CommRing S] [Algebra K S]
  [AddCommGroup M] [Module K M] [Module S M] [IsScalarTower K S M]
lemma quotient_generators {n : ℕ} (x : Fin (n + 1) → S)
    (hx : Algebra.adjoin K (Set.range x) = ⊤) :
    Algebra.adjoin K (Set.range (fun i : Fin n =>
      Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ))) = ⊤ := by
  let q := Ideal.Quotient.mkₐ K (Ideal.span {x 0})
  have he := congrArg (Subalgebra.map q) hx
  rw [AlgHom.map_adjoin, Algebra.map_top,
    (AlgHom.range_eq_top q).mpr (Ideal.Quotient.mk_surjective)] at he
  rw [Fin.range_fin_succ, Set.image_insert_eq, ← Set.range_comp] at he
  have hzero : q (x 0) = 0 := by
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [hzero, Algebra.adjoin_insert_zero] at he
  exact he
lemma finite_of_no_generators [Module.Finite S M]
    (hx : Algebra.adjoin K (∅ : Set S) = ⊤) : Module.Finite K M := by
  have hs : Function.Surjective (algebraMap K S) := by
    apply Algebra.surjective_algebraMap_iff.mpr
    simpa only [Algebra.adjoin_empty] using hx.symm
  exact ⟨by simpa using (Module.Finite.fg_top (R := S) (M := M)).restrictScalars_of_surjective hs⟩
variable (x : S)
lemma ker_smul_killed : Module.IsTorsionBy S (LinearMap.lsmul S M x).ker x := by
  intro m
  apply Subtype.ext
  exact LinearMap.mem_ker.mp m.property
lemma coker_smul_killed : Module.IsTorsionBy S (M ⧸ (LinearMap.lsmul S M x).range) x := by
  apply (Module.isTorsionBy_quotient_iff _ _).mpr
  intro m
  exact ⟨m, rfl⟩
end Lech
end
end OAI
end

-- OAI.RingTheory.Multiplicity.LechHilbertSerre
noncomputable section
namespace OAI
noncomputable section
open MvPowerSeries
open scoped Classical
open scoped TensorProduct
open IsLocalRing
open MvPowerSeries IsLocalRing
open scoped ENNReal
open scoped ENNReal TensorProduct Classical DirectSum
open TensorProduct
open scoped TensorProduct nonZeroDivisors
open scoped nonZeroDivisors
open scoped BigOperators
open scoped nonZeroDivisors TensorProduct
open scoped Classical Pointwise
open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex
open scoped ENNReal ZeroObject
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open HomologicalComplex HomologicalComplex.HomologySequence CategoryTheory.Abelian
namespace Lech
open DirectSum
universe u v w
variable (K : Type u) [Field K]
theorem hilbertSerre (n : ℕ) (S : Type v) (M : Type w)
    [CommRing S] [Algebra K S] [IsNoetherianRing S]
    [AddCommGroup M] [Module S M] [Module K M] [IsScalarTower K S M]
    [Module.Finite S M]
    (x : Fin n → S) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (G : ℕ → Submodule K M) [Decomposition G]
    [∀ i, Module.Finite K (G i)]
    (hG : ∀ j i (m : M), m ∈ G i → x j • m ∈ G (i + 1)) :
    EventuallyPolynomial (fun i => (Module.finrank K (G i) : ℚ)) := by
  induction n generalizing S M with
  | zero =>
      have hx0 : Algebra.adjoin K (∅ : Set S) = ⊤ := by simpa using hx
      let : Module.Finite K M := finite_of_no_generators hx0
      refine ⟨0, ?_⟩
      filter_upwards [Grading.eventually_eq_bot G] with i hi
      rw [hi]
      simp
  | succ n ih =>
      let fS : M →ₗ[S] M := LinearMap.lsmul S M (x 0)
      let f : M →ₗ[K] M := fS.restrictScalars K
      have hf : ∀ i, (G i).map f ≤ G (i + 1) := by
        rintro i _ ⟨m, hm, rfl⟩
        exact hG 0 i m hm
      let P : Submodule S M := fS.ker
      let Q : Submodule S M := fS.range
      let V := M ⧸ Q
      let q : M →ₗ[K] V := Q.mkQ.restrictScalars K
      let S' := S ⧸ Ideal.span {x 0}
      let x' : Fin n → S' := fun j => Ideal.Quotient.mk _ (x j.succ)
      have hx' : Algebra.adjoin K (Set.range x') = ⊤ := quotient_generators x hx
      let hPkill : Module.IsTorsionBy S P (x 0) := ker_smul_killed (M := M) (x 0)
      let hVkill : Module.IsTorsionBy S V (x 0) := coker_smul_killed (M := M) (x 0)
      let : Module S' P := hPkill.module
      let : Module S' V := hVkill.module
      have : IsScalarTower K S' P := inferInstance
      have : IsScalarTower K S' V := inferInstance
      have : IsScalarTower S S' P := inferInstance
      have : IsScalarTower S S' V := inferInstance
      have : Module.Finite S' P := Module.Finite.of_restrictScalars_finite S S' P
      have : Module.Finite S' V := Module.Finite.of_restrictScalars_finite S S' V
      let GP : ℕ → Submodule K P := fun i => (G i).comap (P.subtype.restrictScalars K)
      let GV : ℕ → Submodule K V := Grading.imagePiece G q
      have hPhom : (P.restrictScalars K).IsHomogeneous G := by
        exact Grading.ker_homogeneous G G f hf
      have hQhom : q.ker.IsHomogeneous G := by
        have hker : q.ker = f.range := by
          change (Q.mkQ.restrictScalars K).ker = f.range
          rw [LinearMap.ker_restrictScalars, Submodule.ker_mkQ]
          rfl
        rw [hker]
        exact Grading.range_homogeneous G G f hf
      let : Decomposition GP := Grading.subDecomposition G (P.restrictScalars K) hPhom
      let : Decomposition GV := Grading.imageDecomposition G q Q.mkQ_surjective hQhom
      have (i : ℕ) : Module.Finite K (GP i) := by
        exact Module.Finite.of_injective (Grading.subPieceMap G (P.restrictScalars K) i)
          (by
            intro a b h
            apply Subtype.ext
            apply Subtype.ext
            exact congrArg (fun z : G i => (z : M)) h)
      have (i : ℕ) : Module.Finite K (GV i) := by
        exact Module.Finite.of_surjective (Grading.pieceMap G q i)
          (Grading.pieceMap_surjective G q i)
      have hGP : ∀ j i (m : P), m ∈ GP i → x' j • m ∈ GP (i + 1) := by
        intro j i m hm
        change x j.succ • (m : M) ∈ G (i + 1)
        exact hG j.succ i m hm
      have hGV : ∀ j i (m : V), m ∈ GV i → x' j • m ∈ GV (i + 1) := by
        rintro j i _ ⟨m, hm, rfl⟩
        refine ⟨x j.succ • m, hG j.succ i m hm, ?_⟩
        exact Q.mkQ.map_smul _ _
      have hpolP := ih S' P x' hx' GP hGP
      have hpolV := ih S' V x' hx' GV hGV
      apply EventuallyPolynomial.of_recurrence hpolP hpolV
      intro i
      have hker : q.ker = f.range := by
        rw [LinearMap.ker_restrictScalars, Submodule.ker_mkQ]
        rfl
      have he := Grading.finrank_recurrence G f hf q hker i
      exact_mod_cast he
namespace IdealGraded
variable {A : Type*} [CommRing A]
end IdealGraded
end Lech
namespace Lech.IdealGraded
variable {R : Type*} [CommRing R] [IsNoetherianRing R]
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1200000 in
lemma eventuallyPolynomial_piece (I : Ideal R) [I.IsMaximal] :
    Lech.EventuallyPolynomial (fun n => (Module.finrank (R ⧸ I) (Piece I n) : ℚ)) := by
  let := Ideal.Quotient.field I
  letI : Module (R ⧸ I) (Ring I) := (gradedAlgebra I).toModule
  obtain ⟨n, x, hx, hxmem⟩ := exists_generators I
  have h := Lech.hilbertSerre (R ⧸ I) n (Ring I) (Ring I) x hx (grade I) (by
    intro j i m hm
    simpa only [smul_eq_mul, add_comm] using grade_mul I (hxmem j) hm)
  have he (n : ℕ) : Module.finrank (R ⧸ I) (Piece I n) =
      Module.finrank (R ⧸ I) (grade I n) := (pieceEquiv I n).finrank_eq
  simpa only [he] using h
lemma eventuallyPolynomial_length (I : Ideal R) [I.IsMaximal] :
    Lech.EventuallyPolynomial (fun n => ((Module.length R (R ⧸ I ^ n)).toNat : ℚ)) := by
  have hp := eventuallyPolynomial_piece I
  have he (N : ℕ) : ((Module.length R (R ⧸ I ^ N)).toNat : ℚ) =
      ∑ n ∈ Finset.range N, (Module.finrank (R ⧸ I) (Piece I n) : ℚ) := by
    rw [length_eq_sum]
    simp only [length_piece_eq_finrank]
    rw [← Nat.cast_sum, ENat.toNat_natCast, Nat.cast_sum]
  apply Lech.EventuallyPolynomial.of_sub_succ
  have heq : (fun N => ((Module.length R (R ⧸ I ^ (N + 1))).toNat : ℚ) -
      ((Module.length R (R ⧸ I ^ N)).toNat : ℚ)) =
      (fun N => (Module.finrank (R ⧸ I) (Piece I N) : ℚ)) := by
    funext N
    rw [he, he, Finset.sum_range_succ, add_sub_cancel_left]
  rwa [heq]
end Lech.IdealGraded
end
end OAI
end

-- OAI.RingTheory.Multiplicity.LinearNormalization
noncomputable section
namespace OAI
noncomputable section
open MvPolynomial
local instance ddLocal259x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
namespace Lech.LinearNormalization
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
lemma homogeneous_top_coeff {N d : ℕ} (f : MvPolynomial (Fin (N+1)) k)
    (hf : f.IsHomogeneous d) :
    (finSuccEquiv k N f).coeff d = C (eval (Fin.cons 1 0) f) := by
  have hdeg : (finSuccEquiv k N f).natDegree < d+1 :=
    (natDegree_finSuccEquiv f ▸ degreeOf_le_totalDegree f 0).trans_lt
      (Nat.lt_succ_of_le hf.totalDegree_le)
  have hc (i : ℕ) (hi : i ∈ Finset.range d) :
      constantCoeff ((finSuccEquiv k N f).coeff i) = 0 := by
    apply (hf.finSuccEquiv_coeff_isHomogeneous i (d-i) (by
      have := Finset.mem_range.mp hi; omega)).coeff_eq_zero
    simp only [map_zero]
    have := Finset.mem_range.mp hi
    omega
  have he : eval (Fin.cons 1 0) f = constantCoeff ((finSuccEquiv k N f).coeff d) := by
    simp_rw [eval_eq_eval_mv_eval', Polynomial.eval_one_map,
      Polynomial.eval_eq_sum_range' hdeg,eval_zero,one_pow,mul_one,map_sum,
      Finset.sum_range_succ,Finset.sum_eq_zero hc,zero_add]
  rw [he]
  apply totalDegree_eq_zero_iff_eq_C.mp
  exact (totalDegree_zero_iff_isHomogeneous (Fin N)).mpr
    (hf.finSuccEquiv_coeff_isHomogeneous d 0 (by omega))
lemma homogeneous_relation (G : ℕ → Submodule k A) [GradedAlgebra G]
    {N : ℕ} (x : Fin N → A) (hx : ∀ j,x j ∈ G 1)
    (hdep : ¬ Function.Injective (aeval (R:=k) x)) :
    ∃ d : ℕ, ∃ f : MvPolynomial (Fin N) k,
      f ≠ 0 ∧ f.IsHomogeneous d ∧ aeval x f = 0 := by
  classical
  have hk : RingHom.ker (aeval (R:=k) x).toRingHom ≠ ⊥ := by
    exact fun he => hdep ((RingHom.injective_iff_ker_eq_bot _).mpr he)
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  change aeval x f = 0 at hf
  have hn : ∃ d∈Finset.range (f.totalDegree+1),homogeneousComponent d f ≠ 0 := by
    by_contra! hn
    exact hf0 (by rw [← sum_homogeneousComponent f]; exact Finset.sum_eq_zero hn)
  obtain ⟨d,_,hd⟩ := hn
  refine ⟨d,homogeneousComponent d f,hd,homogeneousComponent_isHomogeneous _ _,?_⟩
  let g := Grading.polynomialMap G x hx
  have hh := g.map_directSumDecompose (x:=f) (i:=d)
  have hc : (DirectSum.decompose (homogeneousSubmodule (Fin N) k) f d :
      MvPolynomial (Fin N) k) = homogeneousComponent d f := by
    change ((inferInstance : DirectSum.Decomposition
      (homogeneousSubmodule (Fin N) k)).decompose' f d : MvPolynomial (Fin N) k) = _
    rw [Subsingleton.elim (inferInstance : DirectSum.Decomposition
      (homogeneousSubmodule (Fin N) k)) MvPolynomial.decomposition]
    exact MvPolynomial.decomposition.decompose'_apply f d
  rw [hc] at hh
  change aeval x (homogeneousComponent d f) =
    (DirectSum.decompose G (aeval x f) d : A) at hh
  rw [hf] at hh
  simpa using hh
lemma exists_homogeneous_direction [Infinite k] {N d : ℕ}
    (f : MvPolynomial (Fin N) k) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    ∃ a : Fin N → k,eval a f ≠ 0 := by
  by_contra! ha
  exact hf0 (hf.eq_zero_of_forall_eval_eq_zero ha)
def linearChange {N : ℕ} (a : Fin (N+1) → k) :
    MvPolynomial (Fin (N+1)) k →ₐ[k] MvPolynomial (Fin (N+1)) k :=
  aeval (Fin.cons (C (a 0)*X 0) (fun i => X i.succ + C (a i.succ)*X 0))
lemma linearChange_homogeneous {N d : ℕ} (a : Fin (N+1) → k)
    (f : MvPolynomial (Fin (N+1)) k) (hf : f.IsHomogeneous d) :
    (linearChange a f).IsHomogeneous d := by
  let g : Fin (N+1) → MvPolynomial (Fin (N+1)) k :=
    Fin.cons (C (a 0)*X 0) (fun i => X i.succ + C (a i.succ)*X 0)
  have hg (i : Fin (N+1)) : (g i).IsHomogeneous 1 := by
    cases i using Fin.cases with
    | zero => exact isHomogeneous_C_mul_X _ _
    | succ i => exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
  have H : (aeval g f).IsHomogeneous (1*d) := hf.aeval g hg
  change (aeval g f).IsHomogeneous d
  simpa only [Nat.one_mul] using H
lemma linearChange_eval {N : ℕ} (a : Fin (N+1) → k)
    (f : MvPolynomial (Fin (N+1)) k) :
    eval (Fin.cons 1 0) (linearChange a f) = eval a f := by
  change ((aeval (Fin.cons 1 0)).comp (linearChange a)) f = (aeval a) f
  congr 1
  ext i
  cases i using Fin.cases <;> simp [linearChange]
lemma linearChange_leadingCoeff {N d : ℕ} (a : Fin (N+1) → k)
    (f : MvPolynomial (Fin (N+1)) k) (hf : f.IsHomogeneous d)
    (ha : eval a f ≠ 0) :
    (finSuccEquiv k N (linearChange a f)).leadingCoeff = C (eval a f) := by
  have hc := homogeneous_top_coeff (linearChange a f) (linearChange_homogeneous a f hf)
  rw [linearChange_eval] at hc
  have hle : (finSuccEquiv k N (linearChange a f)).natDegree ≤ d :=
    (natDegree_finSuccEquiv (linearChange a f) ▸
      degreeOf_le_totalDegree (linearChange a f) 0).trans
      (linearChange_homogeneous a f hf).totalDegree_le
  have hne : (finSuccEquiv k N (linearChange a f)).coeff d ≠ 0 := by
    rw [hc]; exact C_ne_zero.mpr ha
  have he : (finSuccEquiv k N (linearChange a f)).natDegree = d :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)
  rwa [Polynomial.leadingCoeff,he]
lemma finSucc_aeval {N : ℕ} (y : Fin N → A) (b : A)
    (f : MvPolynomial (Fin (N+1)) k) :
    Polynomial.aevalTower (aeval (R:=k) y) b (finSuccEquiv k N f) =
      aeval (Fin.cons b y) f := by
  change ((Polynomial.aevalTower (aeval y) b).comp (finSuccEquiv k N).toAlgHom) f = _
  congr 1
  ext i
  cases i using Fin.cases <;> simp [finSuccEquiv_X_zero,finSuccEquiv_X_succ]
lemma linearChange_substitution {N : ℕ} (x : Fin (N+1) → A)
    (a : Fin (N+1) → k) (ha : a 0 ≠ 0) :
    (aeval (Fin.cons ((a 0)⁻¹ • x 0)
      (fun i => x i.succ - a i.succ • ((a 0)⁻¹ • x 0)))).comp (linearChange a) =
      aeval (R:=k) x := by
  ext i
  cases i using Fin.cases with
  | zero => simp [linearChange,← Algebra.smul_def,smul_smul,ha]
  | succ i =>
    simp only [AlgHom.comp_apply,linearChange,aeval_X,Fin.cons_succ,map_add,map_mul,
      aeval_C,Fin.cons_zero]
    rw [← Algebra.smul_def,sub_add_cancel]
lemma integral_over_reduced_generators {N d : ℕ} (x : Fin (N+1) → A)
    (a : Fin (N+1) → k) (ha0 : a 0 ≠ 0)
    (f : MvPolynomial (Fin (N+1)) k) (hf : f.IsHomogeneous d)
    (ha : eval a f ≠ 0) (hx : aeval x f = 0) :
    ∀ j, IsIntegral (Algebra.adjoin k (Set.range
      (fun i : Fin N => x i.succ - a i.succ • ((a 0)⁻¹ • x 0)))) (x j) := by
  classical
  let b : A := (a 0)⁻¹ • x 0
  let y : Fin N → A := fun i => x i.succ - a i.succ • b
  let B := Algebra.adjoin k (Set.range y)
  let ψ : MvPolynomial (Fin N) k →ₐ[k] B :=
    aeval (fun i => ⟨y i,Algebra.subset_adjoin (Set.mem_range_self i)⟩)
  let P := finSuccEquiv k N (linearChange a f)
  have hunit : IsUnit P.leadingCoeff := by
    rw [linearChange_leadingCoeff a f hf ha]
    exact ha.isUnit.map C
  let Q := hunit.unit⁻¹.val • P
  have hmon : Q.Monic := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hunit
  have hroot : Polynomial.aevalTower (aeval (R:=k) y) b P = 0 := by
    rw [finSucc_aeval]
    change ((aeval (Fin.cons b y)).comp (linearChange a)) f = 0
    rw [linearChange_substitution x a ha0]
    exact hx
  have hrootQ : Polynomial.aevalTower (aeval (R:=k) y) b Q = 0 := by
    change Polynomial.aevalTower (aeval y) b (hunit.unit⁻¹.val • P) = 0
    rw [Polynomial.smul_eq_C_mul,map_mul,hroot,mul_zero]
  have hm : ((Polynomial.aeval b).restrictScalars k).comp (Polynomial.mapAlgHom ψ) =
      Polynomial.aevalTower (aeval (R:=k) y) b := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro r
      simp only [AlgHom.comp_apply,Polynomial.CAlgHom_apply,Polynomial.coe_mapAlgHom,
        Polynomial.map_C,AlgHom.restrictScalars_apply,Polynomial.aeval_C,
        Polynomial.aevalTower_C]
      have he : B.val.comp ψ = aeval y := by ext i; simp [ψ]
      exact AlgHom.congr_fun he r
    · simp
  have hb : IsIntegral B b := by
    refine ⟨Polynomial.map ψ.toRingHom Q,hmon.map _,?_⟩
    change (((Polynomial.aeval b).restrictScalars k).comp
      (Polynomial.mapAlgHom ψ)) Q = 0
    rw [hm]
    exact hrootQ
  have hx0 : a 0 • b = x 0 := by simp [b,smul_smul,ha0]
  intro j
  change IsIntegral B (x j)
  cases j using Fin.cases with
  | zero => rw [← hx0]; exact hb.smul (a 0)
  | succ i =>
    have hy : IsIntegral B (y i) := isIntegral_algebraMap
      (x:= (⟨y i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : B))
    have h := hy.add (hb.smul (a i.succ))
    simpa only [y,sub_add_cancel] using h
end Lech.LinearNormalization
end
end OAI
end

-- OAI.RingTheory.Multiplicity.GradedLinearNormalization
noncomputable section
namespace OAI
noncomputable section
open MvPolynomial
namespace Lech.LinearNormalization
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
lemma exists_direction_first_nonzero [Infinite k] {N d : ℕ}
    (f : MvPolynomial (Fin (N+1)) k) (hf : f.IsHomogeneous d) (hne : f ≠ 0) :
    ∃ a : Fin (N+1) → k, a 0 ≠ 0 ∧ eval a f ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_homogeneous_direction (f*X 0)
    (hf.mul (isHomogeneous_X k (0 : Fin (N+1)))) (mul_ne_zero hne (X_ne_zero _))
  simp only [map_mul,eval_X,ne_eq,mul_eq_zero,not_or] at ha
  exact ⟨a,ha.2,ha.1⟩
lemma integrality_descends_through_adjoin {N s : ℕ}
    (y : Fin N → A) (z : Fin s → A)
    (hz : ∀ j,z j ∈ (Algebra.adjoin k (Set.range y)))
    (hy : ∀ i,IsIntegral (Algebra.adjoin k (Set.range z)) (y i))
    {x : A} (hx : IsIntegral (Algebra.adjoin k (Set.range y)) x) :
    IsIntegral (Algebra.adjoin k (Set.range z)) x := by
  let B := Algebra.adjoin k (Set.range y)
  let C := Algebra.adjoin k (Set.range z)
  have hCB : C ≤ B := Algebra.adjoin_le_iff.mpr (by rintro _ ⟨j,rfl⟩; exact hz j)
  let : Algebra C B := (Subalgebra.inclusion hCB).toRingHom.toAlgebra
  let : IsScalarTower k C B := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  let : IsScalarTower C B A := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  have hB : B ≤ (integralClosure C A).restrictScalars k := by
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact hy i
  let ι : B →ₐ[C] A := IsScalarTower.toAlgHom C B A
  let : Algebra.IsIntegral C B := ⟨fun b =>
    (isIntegral_algHom_iff ι Subtype.val_injective).mp (hB b.property)⟩
  exact isIntegral_trans x hx
theorem exists_linear_normalization [Nontrivial A] [Infinite k]
    (G : ℕ → Submodule k A) [GradedAlgebra G] {N : ℕ}
    (x : Fin N → A) (hx : ∀ i,x i ∈ G 1) :
    ∃ s : ℕ, s ≤ N ∧ ∃ z : Fin s → A,
      (∀ j,z j ∈ Submodule.span k (Set.range x)) ∧
      Function.Injective (aeval (R:=k) z) ∧
      (∀ i,IsIntegral (Algebra.adjoin k (Set.range z)) (x i)) := by
  classical
  induction N with
  | zero =>
    refine ⟨0,le_rfl,x,fun i => Fin.elim0 i,?_,fun i => Fin.elim0 i⟩
    exact aeval_injective_iff_of_isEmpty.mpr (algebraMap k A).injective
  | succ N ih =>
    by_cases hind : Function.Injective (aeval (R:=k) x)
    · refine ⟨N+1,le_rfl,x,fun i => Submodule.subset_span (Set.mem_range_self i),hind,?_⟩
      intro i
      exact isIntegral_algebraMap
        (x := (⟨x i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ :
          Algebra.adjoin k (Set.range x)))
    · obtain ⟨d,f,hf0,hf,hrel⟩ := homogeneous_relation G x hx hind
      obtain ⟨a,ha0,ha⟩ := exists_direction_first_nonzero f hf hf0
      let y : Fin N → A := fun i => x i.succ - a i.succ • ((a 0)⁻¹ • x 0)
      have hyspan (i : Fin N) : y i ∈ Submodule.span k (Set.range x) :=
        Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i.succ))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
            (Submodule.subset_span (Set.mem_range_self 0))))
      have hyG (i : Fin N) : y i ∈ G 1 :=
        Submodule.sub_mem _ (hx i.succ)
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hx 0)))
      obtain ⟨s,hs,z,hz,hzi,hyi⟩ := ih y hyG
      have hySpanLe : Submodule.span k (Set.range y) ≤ Submodule.span k (Set.range x) :=
        Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hyspan i)
      have hyAdj : Submodule.span k (Set.range y) ≤
          (Algebra.adjoin k (Set.range y)).toSubmodule :=
        Submodule.span_le.mpr Algebra.subset_adjoin
      refine ⟨s,hs.trans (Nat.le_succ N),z,fun j => hySpanLe (hz j),hzi,?_⟩
      intro i
      apply integrality_descends_through_adjoin y z (fun j => hyAdj (hz j)) hyi
      exact integral_over_reduced_generators x a ha0 f hf ha hrel i
end Lech.LinearNormalization
end
end OAI
end

-- OAI.RingTheory.Multiplicity.LinearNormalizationDimension
noncomputable section
namespace OAI
noncomputable section
open DirectSum MvPolynomial
namespace Lech.LinearNormalization
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
local instance residueField : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
end Lech.LinearNormalization
end
end OAI
end

-- OAI.RingTheory.Multiplicity.FiniteGradedQuotient
noncomputable section
namespace OAI
noncomputable section
open MvPolynomial DirectSum
namespace Lech.LinearNormalization
universe u v w
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
lemma finite_grading_bounded {M : Type v} [AddCommGroup M] [Module k M]
    [Module.Finite k M] (G : ℕ → Submodule k M) [Decomposition G] :
    ∃ c : ℕ, ∀ n, c ≤ n → G n = ⊥ := by
  classical
  obtain ⟨r,x,hx⟩ := Module.Finite.exists_fin (R:=k) (M:=M)
  let c := (Finset.univ : Finset (Fin r)).sup
    (fun i => ((decompose G (x i)).support.sup id)+1)
  refine ⟨c,?_⟩
  intro n hn
  let π : M →ₗ[k] G n := (DFinsupp.lapply n).comp (decomposeLinearEquiv G).toLinearMap
  have hπx (i : Fin r) : π (x i) = 0 := by
    apply DFinsupp.notMem_support_iff.mp
    intro hm
    change n ∈ (decompose G (x i)).support at hm
    have hle : n ≤ (decompose G (x i)).support.sup id := Finset.le_sup (f:=id) hm
    have hlt : ((decompose G (x i)).support.sup id)+1 ≤ c :=
      Finset.le_sup (f:=fun i => ((decompose G (x i)).support.sup id)+1) (Finset.mem_univ i)
    omega
  have hπ : LinearMap.ker π = ⊤ := by
    apply top_unique
    rw [← hx]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hπx i)
  apply eq_bot_iff.mpr
  intro a ha
  have hz : π a = 0 := by
    change a ∈ LinearMap.ker π
    rw [hπ]; trivial
  have he : (π a : M) = a := decompose_of_mem_same G ha
  rw [← he,hz]
  exact Submodule.zero_mem _
end Lech.LinearNormalization
end
end OAI
end

-- OAI.RingTheory.Multiplicity.AssociatedGradedReduction
noncomputable section
namespace OAI
noncomputable section
open DirectSum
namespace Lech.LinearNormalization
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
lemma homogeneous_span_coefficients (G : ℕ → Submodule k A) [GradedAlgebra G]
    {s n : ℕ} (z : Fin s → A) (hz : ∀ i,z i ∈ G 1)
    {a : A} (ha : a ∈ G (n+1)) (hi : a ∈ Ideal.span (Set.range z)) :
    ∃ c : Fin s → A,(∀ i,c i ∈ G n) ∧ ∑ i,c i*z i = a := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hi
  let π : A →ₗ[k] A := (G (n+1)).subtype.comp
    ((DFinsupp.lapply (n+1)).comp (decomposeLinearEquiv G).toLinearMap)
  have hπ : π a = a := decompose_of_mem_same G ha
  have hsum := congrArg π hc
  rw [map_sum,hπ] at hsum
  refine ⟨fun i => (decompose G (c i) n : A),fun i => (decompose G (c i) n).property,?_⟩
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro i _
  exact (coe_decompose_mul_add_of_right_mem G (hz i)).symm
end Lech.LinearNormalization
namespace Lech.IdealGraded
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
end Lech.IdealGraded
end
end OAI
end
