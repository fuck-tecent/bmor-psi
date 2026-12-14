import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book018AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book020Valuation
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book021Valuation

-- ClassFieldTheory.AbstractClassFieldTheory.Degree.NormConjugation
section
namespace ClassFormation

open KummerTheory

open CyclicCohomology

noncomputable section

open scoped BigOperators

universe u

section GroupOnly

variable {G : Type u} [Group G] [TopologicalSpace G]

theorem conjugateClosedSubgroup_mono [ContinuousMul G]
    {K L : ClosedSubgroup G} (hLK : L.toSubgroup ≤ K.toSubgroup)
    (s : G) :
    (conjugateClosedSubgroup L s).toSubgroup ≤
      (conjugateClosedSubgroup K s).toSubgroup := by
  intro x hx
  change x ∈ conjugateClosedSubgroup L s at hx
  change x ∈ conjugateClosedSubgroup K s
  rw [conjugateClosedSubgroup_mem] at hx ⊢
  exact hLK hx

def conjugateSubgroupEquiv [ContinuousMul G]
    (K : ClosedSubgroup G) (s : G) :
    K.toSubgroup ≃* (conjugateClosedSubgroup K s).toSubgroup where
  toFun k := ⟨s⁻¹ * k.1 * s, by
    change s⁻¹ * k.1 * s ∈ conjugateClosedSubgroup K s
    rw [conjugateClosedSubgroup_mem]
    convert k.2 using 1
    simp [mul_assoc]⟩
  invFun x := ⟨s * x.1 * s⁻¹,
    (conjugateClosedSubgroup_mem K s x.1).mp x.2⟩
  left_inv k := by
    apply Subtype.ext
    simp [mul_assoc]
  right_inv x := by
    apply Subtype.ext
    simp [mul_assoc]
  map_mul' a b := by
    apply Subtype.ext
    simp [mul_assoc]

@[simp]
theorem conjugateSubgroupEquiv_apply_coe [ContinuousMul G]
    (K : ClosedSubgroup G) (s : G) (k : K.toSubgroup) :
    (conjugateSubgroupEquiv K s k).1 = s⁻¹ * k.1 * s :=
  rfl

theorem map_extensionSubgroup_conjugate [ContinuousMul G]
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G) :
    (extensionSubgroup K L hLK).map
        (conjugateSubgroupEquiv K s).toMonoidHom =
      extensionSubgroup (conjugateClosedSubgroup K s)
        (conjugateClosedSubgroup L s)
        (conjugateClosedSubgroup_mono hLK s) := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    change s⁻¹ * k.1 * s ∈ conjugateClosedSubgroup L s
    rw [conjugateClosedSubgroup_mem]
    simpa [mul_assoc] using hk
  · intro hx
    refine ⟨(conjugateSubgroupEquiv K s).symm x, ?_, ?_⟩
    · change s * x.1 * s⁻¹ ∈ L.toSubgroup
      exact (conjugateClosedSubgroup_mem L s x.1).mp hx
    · exact (conjugateSubgroupEquiv K s).apply_symm_apply x

noncomputable def relativeConjugateCosetEquiv [ContinuousMul G]
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G) :
    (K.toSubgroup ⧸ extensionSubgroup K L hLK) ≃
      ((conjugateClosedSubgroup K s).toSubgroup ⧸
        extensionSubgroup (conjugateClosedSubgroup K s)
          (conjugateClosedSubgroup L s)
          (conjugateClosedSubgroup_mono hLK s)) :=
  Quotient.congr (conjugateSubgroupEquiv K s).toEquiv (by
    intro x y
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    let e := conjugateSubgroupEquiv K s
    let H := extensionSubgroup K L hLK
    let Hs := extensionSubgroup (conjugateClosedSubgroup K s)
      (conjugateClosedSubgroup L s)
      (conjugateClosedSubgroup_mono hLK s)
    have hmap : H.map e.toMonoidHom = Hs :=
      map_extensionSubgroup_conjugate K L hLK s
    change x⁻¹ * y ∈ H ↔ (e x)⁻¹ * e y ∈ Hs
    rw [← hmap]
    constructor
    · intro hxy
      refine ⟨x⁻¹ * y, hxy, ?_⟩
      simp
    · rintro ⟨z, hz, hez⟩
      have heq : z = x⁻¹ * y := by
        apply e.injective
        simpa using hez
      simpa [heq] using hz)

@[simp]
theorem relativeConjugateCosetEquiv_mk [ContinuousMul G]
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G)
    (k : K.toSubgroup) :
    relativeConjugateCosetEquiv K L hLK s (QuotientGroup.mk k) =
      QuotientGroup.mk (conjugateSubgroupEquiv K s k) :=
  rfl

instance conjugateExtension_normal [ContinuousMul G]
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G)
    [hLnormal : (extensionSubgroup K L hLK).Normal] :
    (extensionSubgroup (conjugateClosedSubgroup K s)
      (conjugateClosedSubgroup L s)
      (conjugateClosedSubgroup_mono hLK s)).Normal := by
  rw [← map_extensionSubgroup_conjugate K L hLK s]
  exact Subgroup.Normal.map hLnormal
    (conjugateSubgroupEquiv K s).toMonoidHom
    (conjugateSubgroupEquiv K s).surjective

noncomputable def finiteReciprocityNaturalityConjugation
    [ContinuousMul G] (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G)
    [hLnormal : (extensionSubgroup K L hLK).Normal] :
    (K.toSubgroup ⧸ extensionSubgroup K L hLK) ≃*
      ((conjugateClosedSubgroup K s).toSubgroup ⧸
        extensionSubgroup (conjugateClosedSubgroup K s)
          (conjugateClosedSubgroup L s)
          (conjugateClosedSubgroup_mono hLK s)) :=
  QuotientGroup.congr
    (extensionSubgroup K L hLK)
    (extensionSubgroup (conjugateClosedSubgroup K s)
      (conjugateClosedSubgroup L s)
      (conjugateClosedSubgroup_mono hLK s))
    (conjugateSubgroupEquiv K s)
    (map_extensionSubgroup_conjugate K L hLK s)

@[simp]
theorem finiteReciprocityNaturalityConjugation_mk [ContinuousMul G]
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    (k : K.toSubgroup) :
    finiteReciprocityNaturalityConjugation K L hLK s (QuotientGroup.mk k) =
      QuotientGroup.mk (conjugateSubgroupEquiv K s k) := by
  exact QuotientGroup.congr_mk' _ _ _ _ k

theorem finite_conjugateExtension [ContinuousMul G]
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G)
    [hLfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    Finite ((conjugateClosedSubgroup K s).toSubgroup ⧸
      extensionSubgroup (conjugateClosedSubgroup K s)
        (conjugateClosedSubgroup L s)
        (conjugateClosedSubgroup_mono hLK s)) :=
  Finite.of_equiv
    (K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (relativeConjugateCosetEquiv K L hLK s)

end GroupOnly

section Representation

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

private theorem relativeCosetAction_conjugate
    [ContinuousMul G] (A : Rep ℤ G)
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G)
    (a : ambientFixedAddSubgroup A L)
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK) :
    relativeCosetAction A (conjugateClosedSubgroup K s)
        (conjugateClosedSubgroup L s)
        (conjugateClosedSubgroup_mono hLK s)
        (conjugateFixedElement A L s a)
        (relativeConjugateCosetEquiv K L hLK s q) =
      A.ρ s⁻¹ (relativeCosetAction A K L hLK a q) := by
  refine Quotient.inductionOn' q ?_
  intro k
  rw [relativeConjugateCosetEquiv_mk, relativeCosetAction_mk,
    relativeCosetAction_mk, conjugateFixedElement_coe]
  calc
    A.ρ (s⁻¹ * k.1 * s) (A.ρ s⁻¹ a.1) =
        A.ρ ((s⁻¹ * k.1 * s) * s⁻¹) a.1 := by
      have hm := congrArg (fun φ => φ a.1)
        (map_mul A.ρ (s⁻¹ * k.1 * s) s⁻¹)
      exact hm.symm
    _ = A.ρ (s⁻¹ * k.1) a.1 := by
      congr 2
      simp [mul_assoc]
    _ = A.ρ s⁻¹ (A.ρ k.1 a.1) := by
      exact congrArg (fun φ => φ a.1) (map_mul A.ρ s⁻¹ k.1)

theorem relativeNorm_conjugate_apply
    [ContinuousMul G] (A : Rep ℤ G)
    (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup) (s : G)
    [hLfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : ambientFixedAddSubgroup A L) :
    letI : Finite ((conjugateClosedSubgroup K s).toSubgroup ⧸
        extensionSubgroup (conjugateClosedSubgroup K s)
          (conjugateClosedSubgroup L s)
          (conjugateClosedSubgroup_mono hLK s)) :=
      finite_conjugateExtension K L hLK s
    relativeNorm A (conjugateClosedSubgroup K s)
        (conjugateClosedSubgroup L s)
        (conjugateClosedSubgroup_mono hLK s)
        (conjugateFixedElement A L s a) =
      conjugateFixedElement A K s (relativeNorm A K L hLK a) := by
  let hConj := conjugateClosedSubgroup_mono hLK s
  let := Fintype.ofFinite
    (K.toSubgroup ⧸ extensionSubgroup K L hLK)
  let e := relativeConjugateCosetEquiv K L hLK s
  let conjugateFintype : Fintype
      ((conjugateClosedSubgroup K s).toSubgroup ⧸
        extensionSubgroup (conjugateClosedSubgroup K s)
          (conjugateClosedSubgroup L s) hConj) :=
    Fintype.ofEquiv (K.toSubgroup ⧸ extensionSubgroup K L hLK) e
  have hconjugateFintype : Fintype.ofFinite
      ((conjugateClosedSubgroup K s).toSubgroup ⧸
        extensionSubgroup (conjugateClosedSubgroup K s)
          (conjugateClosedSubgroup L s) hConj) = conjugateFintype :=
    Subsingleton.elim _ _
  apply Subtype.ext
  simp only [relativeNorm_apply_coe, relativeNormValue,
    conjugateFixedElement_coe]
  rw [hconjugateFintype]
  calc
    ∑ q, relativeCosetAction A (conjugateClosedSubgroup K s)
        (conjugateClosedSubgroup L s) hConj
        (conjugateFixedElement A L s a) q =
      ∑ q, relativeCosetAction A (conjugateClosedSubgroup K s)
        (conjugateClosedSubgroup L s) hConj
        (conjugateFixedElement A L s a) (e q) := by
          exact (e.sum_comp fun q =>
            relativeCosetAction A (conjugateClosedSubgroup K s)
              (conjugateClosedSubgroup L s) hConj
              (conjugateFixedElement A L s a) q).symm
    _ = ∑ q, A.ρ s⁻¹ (relativeCosetAction A K L hLK a q) := by
      apply Finset.sum_congr rfl
      intro q _
      exact relativeCosetAction_conjugate A K L hLK s a q
    _ = A.ρ s⁻¹ (∑ q, relativeCosetAction A K L hLK a q) := by
      rw [map_sum]

end Representation

end
end ClassFormation
end


-- ValuedFieldTheory.Valuation.Henselian.IrreduciblePolynomialLifting
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem irreduciblePolynomial_not_irreducible_of_field_factor_natDegree_lt
    {K : Type*} [Field K] {f g h : K[X]}
    (hfactor : f = g * h)
    (hgpos : 0 < g.natDegree)
    (hglt : g.natDegree < f.natDegree) :
    ¬ Irreducible f := by
  intro hirr
  have hg_notunit : ¬ IsUnit g := by
    intro hgunit
    exact (Nat.ne_of_gt hgpos) (Polynomial.natDegree_eq_zero_of_isUnit hgunit)
  rcases hirr.isUnit_or_isUnit hfactor with hgunit | hhunit
  · exact hg_notunit hgunit
  · have hg_ne : g ≠ 0 := by
      intro hgzero
      simp [hgzero] at hgpos
    have hh_ne : h ≠ 0 := hhunit.ne_zero
    have hdeg : f.natDegree = g.natDegree := by
      simpa [hfactor, Polynomial.natDegree_eq_zero_of_isUnit hhunit] using
        (Polynomial.natDegree_mul hg_ne hh_ne)
    exact (Nat.ne_of_lt hglt) hdeg.symm

theorem irreduciblePolynomial_not_irreducible_of_valuation_factorization
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {F G H : (absoluteValueValuationSubring v hnonarch)[X]}
    {f : K[X]} {r : ℕ}
    (hFmap : F.map (algebraMap
        (absoluteValueValuationSubring v hnonarch) K) = f)
    (hFdegree : F.natDegree = f.natDegree)
    (hfactor : F = G * H)
    (hGdegree : G.natDegree = r)
    (hrpos : 0 < r)
    (hrlt : r < F.natDegree) :
    ¬ Irreducible f := by
  let V := absoluteValueValuationSubring v hnonarch
  let φ : V →+* K := algebraMap V K
  have hφinj : Function.Injective φ := by
    intro x y hxy
    exact Subtype.ext (by simpa [φ] using hxy)
  let Gk : K[X] := G.map φ
  let Hk : K[X] := H.map φ
  have hfacK : f = Gk * Hk := by
    calc
      f = F.map φ := hFmap.symm
      _ = (G * H).map φ := by rw [hfactor]
      _ = G.map φ * H.map φ := by simp [Polynomial.map_mul]
      _ = Gk * Hk := rfl
  have hGkDegree : Gk.natDegree = r := by
    calc
      Gk.natDegree = G.natDegree := by
        simpa [Gk] using Polynomial.natDegree_map_eq_of_injective hφinj G
      _ = r := hGdegree
  have hGkpos : 0 < Gk.natDegree := by
    simpa [hGkDegree] using hrpos
  have hGklt : Gk.natDegree < f.natDegree := by
    simpa [hGkDegree, hFdegree] using hrlt
  exact irreduciblePolynomial_not_irreducible_of_field_factor_natDegree_lt
    hfacK hGkpos hGklt

theorem irreduciblePolynomial_polynomial_ne_zero_of_eq_X_pow_mul_of_coeff_zero_ne_zero
    {k : Type*} [Field k] {P Q : k[X]} {r : ℕ}
    (hfactor : P = Polynomial.X ^ r * Q)
    (hQ0 : Q.coeff 0 ≠ 0) :
    P ≠ 0 := by
  have hQne : Q ≠ 0 := by
    intro hQzero
    exact hQ0 (by simp [hQzero])
  rw [hfactor]
  exact mul_ne_zero (pow_ne_zero r Polynomial.X_ne_zero) hQne

theorem irreduciblePolynomial_hensel_reduction_factor_input_not_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ}
    (hrpos : 0 < r) (hrlt : r < F.natDegree)
    (hfactor :
      F.map (IsLocalRing.residue
          (absoluteValueValuationSubring v hnonarch)) =
        Polynomial.X ^ r *
          (F.map (IsLocalRing.residue
            (absoluteValueValuationSubring v hnonarch)) /ₘ
              Polynomial.X ^ r))
    (hnatDegree : (Polynomial.X ^ r :
        (IsLocalRing.ResidueField
          (absoluteValueValuationSubring v hnonarch))[X]).natDegree =
        r)
    (hcoprime : IsCoprime (Polynomial.X ^ r)
      (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r))
    (hQ0 : ((F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r).coeff 0) ≠ 0)
    {f : K[X]}
    (hFmap : F.map (algebraMap
        (absoluteValueValuationSubring v hnonarch) K) = f)
    (hFdegree : F.natDegree = f.natDegree) :
    ¬ Irreducible f := by
  let V := absoluteValueValuationSubring v hnonarch
  let k := IsLocalRing.ResidueField V
  let fbar : k[X] := F.map (IsLocalRing.residue V)
  let qbar : k[X] := fbar /ₘ Polynomial.X ^ r
  have hprim : F.map (IsLocalRing.residue V) ≠ 0 := by
    exact
      irreduciblePolynomial_polynomial_ne_zero_of_eq_X_pow_mul_of_coeff_zero_ne_zero
        hfactor hQ0
  rcases henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing
      (R := V) (f := F) (gbar := (Polynomial.X ^ r : k[X])) (hbar := qbar)
      hprim (by simpa [V, k, fbar, qbar] using hfactor) hcoprime with
    ⟨G, H, hGdegree_res, _hHle, hGH, _hGmap, _hHmap⟩
  have hGdegree : G.natDegree = r := hGdegree_res.trans hnatDegree
  exact irreduciblePolynomial_not_irreducible_of_valuation_factorization
    v hnonarch hFmap hFdegree hGH hGdegree hrpos hrlt

theorem irreduciblePolynomial_field_coeffs_hensel_input_not_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    (f : K[X])
    (hfcoeff : ∀ i : ℕ, v (f.coeff i) ≤ 1)
    (hconst : v (f.coeff 0) < 1)
    (hlead : v f.leadingCoeff < 1)
    {n : ℕ} (hn : v (f.coeff n) = 1) :
    ¬ Irreducible f := by
  rcases irreduciblePolynomial_exists_hensel_reduction_factor_input_of_field_coeffs
      v hnonarch f hfcoeff hconst hlead hn with
    ⟨F, r, hFmap, hFdegree, hrpos, hrlt, hfactor, hnatDegree, hcoprime, hQ0⟩
  exact irreduciblePolynomial_hensel_reduction_factor_input_not_irreducible
    v hnonarch F hrpos hrlt hfactor hnatDegree hcoprime hQ0
    hFmap hFdegree

theorem irreduciblePolynomial_normalized_scale_hensel_input_not_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m)
    (hconst : v (f.coeff 0) < m)
    (hlead : v f.leadingCoeff < m) :
    let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
    ¬ Irreducible g := by
  let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
  rcases irreduciblePolynomial_normalized_scale_hensel_reduction_factor_input
      v hnonarch hmpos hnmax hbound hconst hlead with
    ⟨F, r, hFmap, hFdegree, hrpos, hrlt, hfactor, hnatDegree, hcoprime, hQ0⟩
  exact irreduciblePolynomial_hensel_reduction_factor_input_not_irreducible
    v hnonarch F hrpos hrlt hfactor hnatDegree hcoprime hQ0
    hFmap hFdegree

theorem irreduciblePolynomial_irreducible_normalized_scale_of_irreducible
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hirr : Irreducible f) :
    Irreducible (Polynomial.C (f.coeff n)⁻¹ * f) := by
  have hmne : m ≠ 0 := ne_of_gt hmpos
  have hn_ne : f.coeff n ≠ 0 := by
    intro hzero
    have h0m : (0 : ℝ) = m := by
      simpa [hzero] using hnmax
    exact hmne h0m.symm
  have hunit :
      IsUnit (Polynomial.C (f.coeff n)⁻¹ : K[X]) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hn_ne))
  exact (irreducible_isUnit_mul hunit).2 hirr

theorem irreduciblePolynomial_not_both_endpoint_abs_lt_coeff_max_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hirr : Irreducible f)
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m) :
    ¬ (v (f.coeff 0) < m ∧ v f.leadingCoeff < m) := by
  intro hend
  have hscaled_irreducible :
      Irreducible (Polynomial.C (f.coeff n)⁻¹ * f) :=
    irreduciblePolynomial_irreducible_normalized_scale_of_irreducible
      v hmpos hnmax hirr
  have hscaled_not_irreducible :
      ¬ Irreducible (Polynomial.C (f.coeff n)⁻¹ * f) :=
    irreduciblePolynomial_normalized_scale_hensel_input_not_irreducible
      v hnonarch hmpos hnmax hbound hend.1 hend.2
  exact hscaled_not_irreducible hscaled_irreducible

theorem irreduciblePolynomial_coeff_max_le_endpoint_max_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hirr : Irreducible f)
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m) :
    m ≤ max (v (f.coeff 0)) (v f.leadingCoeff) := by
  by_contra hnot
  have hmaxlt : max (v (f.coeff 0)) (v f.leadingCoeff) < m :=
    lt_of_not_ge hnot
  have hconst : v (f.coeff 0) < m :=
    (le_max_left (v (f.coeff 0)) (v f.leadingCoeff)).trans_lt hmaxlt
  have hlead : v f.leadingCoeff < m :=
    (le_max_right (v (f.coeff 0)) (v f.leadingCoeff)).trans_lt hmaxlt
  exact irreduciblePolynomial_not_both_endpoint_abs_lt_coeff_max_of_irreducible
    v hnonarch hirr hmpos hnmax hbound ⟨hconst, hlead⟩

theorem irreduciblePolynomial_coeff_abs_le_endpoint_max_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} (hirr : Irreducible f) :
    ∀ i : ℕ, v (f.coeff i) ≤ max (v (f.coeff 0)) (v f.leadingCoeff) := by
  rcases irreduciblePolynomial_exists_coeff_abs_max_of_ne_zero
      v hirr.ne_zero with
    ⟨m, n, hmpos, _hnle, hnmax, hbound⟩
  have hmle : m ≤ max (v (f.coeff 0)) (v f.leadingCoeff) :=
    irreduciblePolynomial_coeff_max_le_endpoint_max_of_irreducible
      v hnonarch hirr hmpos hnmax hbound
  intro i
  exact (hbound i).trans hmle

theorem irreduciblePolynomial_monic_coeff_abs_le_one_of_const_abs_le_one_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} (hirr : Irreducible f)
    (hmonic : f.Monic)
    (hconst : v (f.coeff 0) ≤ 1) :
    ∀ i : ℕ, v (f.coeff i) ≤ 1 := by
  have hlead : v f.leadingCoeff = 1 := by
    rw [hmonic.leadingCoeff]
    simp
  have hendpoint :
      max (v (f.coeff 0)) (v f.leadingCoeff) ≤ 1 := by
    rw [hlead]
    exact max_le hconst le_rfl
  intro i
  exact
    (irreduciblePolynomial_coeff_abs_le_endpoint_max_of_irreducible
      v hnonarch hirr i).trans hendpoint

theorem irreduciblePolynomial_exists_valuation_lift_of_monic_const_abs_le_one_of_irreducible
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    [IsPrecomplete (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    [IsHausdorff (IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch))
      (absoluteValueValuationSubring v hnonarch)]
    {f : K[X]} (hirr : Irreducible f)
    (hmonic : f.Monic)
    (hconst : v (f.coeff 0) ≤ 1) :
    ∃ F : (absoluteValueValuationSubring v hnonarch)[X],
      F.map (algebraMap
          (absoluteValueValuationSubring v hnonarch) K) = f ∧
        F.natDegree = f.natDegree := by
  rcases
      exists_polynomial_over_absoluteValueUnitBallSubringAsValuationSubring_of_coeff_abs_le_one
        v hnonarch f
        (irreduciblePolynomial_monic_coeff_abs_le_one_of_const_abs_le_one_of_irreducible
          v hnonarch hirr hmonic hconst) with
    ⟨F, hmap, hdegree, _hcoeff⟩
  exact ⟨F, hmap, hdegree⟩

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.Valuation.Henselian.Factorization.Complete
section
noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

theorem henselFactorization_complete_exists_factorization
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {f : (absoluteValueValuationSubring v hnonarch)[X]}
    {gbar hbar : (IsLocalRing.ResidueField
      (absoluteValueValuationSubring v hnonarch))[X]}
    (hprim : f.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch)) ≠ 0)
    (hfbar : f.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch)) =
        gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ G H :
        (absoluteValueValuationSubring v hnonarch)[X],
      f = G * H ∧
        G.natDegree = gbar.natDegree ∧
          G.map (IsLocalRing.residue
            (absoluteValueValuationSubring v hnonarch)) =
              gbar ∧
            H.map (IsLocalRing.residue
              (absoluteValueValuationSubring v hnonarch)) =
                hbar := by
  let V := absoluteValueValuationSubring v hnonarch
  let hpre :
      ∀ π : V, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal V →
        IsPrecomplete (Ideal.span ({π} : Set V)) V := by
    intro π hπne hπmem
    exact principalPrecomplete_of_complete
      v hcomplete hnonarch hπne hπmem
  let hhaus :
      ∀ π : V, π ≠ 0 → π ∈ IsLocalRing.maximalIdeal V →
        IsHausdorff (Ideal.span ({π} : Set V)) V := by
    intro π hπne hπmem
    exact principalHausdorff_of_nonzero_mem_maximalIdeal
      v hnonarch hπne hπmem
  rcases
      henselFactorization_exists_limit_factorization_of_residual_factors_valuationRing_principal
        (R := V) hpre hhaus
        (f := f) (gbar := gbar) (hbar := hbar)
        hprim hfbar hcop with
    ⟨G, H, hGdegree, _hHle, hfactor, hGmap, hHmap⟩
  exact ⟨G, H, hfactor, hGdegree, hGmap, hHmap⟩

end Valuations
end AlgebraicNumberTheory

end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.ResidueRoots
section
namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

abbrev residueRootsOfUnityGroup [Finite F.residueField] :
    Subgroup F.valuationSubringˣ :=
  rootsOfUnity (Nat.card F.residueField - 1) F.valuationSubring

theorem residueRootPolynomial_derivative_eval_ne_zero
    [Finite F.residueField] (y : F.residueFieldˣ) :
    (((Polynomial.X ^ (Nat.card F.residueField - 1) - 1 :
        Polynomial F.residueField).derivative).eval
          (y : F.residueField)) ≠ 0 := by
  classical
  let := Fintype.ofFinite F.residueField
  have hn :
      ((Nat.card F.residueField - 1 : ℕ) : F.residueField) ≠ 0 := by
    have hunitcard :
        (Fintype.card F.residueFieldˣ : F.residueField) ≠ 0 := by
      simpa using
        (FiniteField.card_cast_subgroup_card_ne_zero
          (K := F.residueField) (⊤ : Subgroup F.residueFieldˣ))
    simpa [Nat.card_eq_fintype_card, Fintype.card_units] using hunitcard
  have hy :
      (y : F.residueField) ^ ((Nat.card F.residueField - 1) - 1) ≠ 0 :=
    pow_ne_zero _ y.ne_zero
  have hmul :
      ((Nat.card F.residueField - 1 : ℕ) : F.residueField) *
          (y : F.residueField) ^
            ((Nat.card F.residueField - 1) - 1) ≠ 0 :=
    mul_ne_zero hn hy
  simpa [Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X_pow, Polynomial.eval_mul] using hmul

theorem exists_residueRootsOfUnity_lift
    [Finite F.residueField] (y : F.residueFieldˣ) :
    ∃ u : F.valuationSubringˣ,
      u ∈ higherPrincipalUnitGroup.residueRootsOfUnityGroup F ∧
        higherPrincipalUnitGroup.residueUnitHom F u = y := by
  classical
  let n := Nat.card F.residueField - 1
  let f : Polynomial F.valuationSubring := Polynomial.X ^ n - 1
  have hnpos : 0 < n := by
    let := Fintype.ofFinite F.residueField
    have hunitpos : 0 < Fintype.card F.residueFieldˣ :=
      Fintype.card_pos_iff.mpr ⟨1⟩
    simpa [n, Nat.card_eq_fintype_card, Fintype.card_units] using hunitpos
  have hf : f.Monic := by
    dsimp [f, n]
    simpa using
      (Polynomial.monic_X_pow_sub_C
        (1 : F.valuationSubring) (ne_of_gt hnpos))
  have hroot : (f.map F.residueMap).eval (y : F.residueField) = 0 := by
    let := Fintype.ofFinite F.residueField
    have hpow :
        (y : F.residueField) ^ (Fintype.card F.residueField - 1) = 1 :=
      FiniteField.pow_card_sub_one_eq_one
        (K := F.residueField) (y : F.residueField) y.ne_zero
    simp [f, n, Nat.card_eq_fintype_card, Polynomial.eval_sub, hpow]
  have hsimple :
      ((f.map F.residueMap).derivative).eval
        (y : F.residueField) ≠ 0 := by
    simpa [f, n] using
      (higherPrincipalUnitGroup.residueRootPolynomial_derivative_eval_ne_zero
        (F := F) y)
  rcases
      F.toHenselianDVF.exists_monic_linear_factor_lift_of_reduced_simple_root
        f hf (y : F.residueField) hroot hsimple with
    ⟨a, q, ha_root, ha_residue, _hlinear, _hq, _hfactor⟩
  have hunit : IsUnit a :=
    (F.residue_ne_zero_iff_isUnit a).1
      (by
        change F.toHenselianDVF.residueMap a ≠ 0
        rw [ha_residue]
        exact y.ne_zero)
  rcases hunit with ⟨u, hu⟩
  have ha_pow : a ^ n = 1 := by
    have ha_eval : f.eval a = 0 := Polynomial.IsRoot.def.mp ha_root
    have hsub : a ^ n - 1 = 0 := by
      simpa [f, n, Polynomial.eval_sub] using ha_eval
    exact sub_eq_zero.mp hsub
  refine ⟨u, ?_, ?_⟩
  · rw [mem_rootsOfUnity]
    apply Units.ext
    change
      (((u : F.toHenselianDVF.valuationSubring) : F.valuationSubring) ^
          (Nat.card F.residueField - 1)) =
        (1 : F.valuationSubring)
    simpa [n, hu] using ha_pow
  · apply Units.ext
    rw [higherPrincipalUnitGroup.residueUnitHom_apply]
    rw [hu]
    exact ha_residue

def residueRootsOfUnityResidueHom [Finite F.residueField] :
    higherPrincipalUnitGroup.residueRootsOfUnityGroup F →* F.residueFieldˣ :=
  (higherPrincipalUnitGroup.residueUnitHom F).comp
    (higherPrincipalUnitGroup.residueRootsOfUnityGroup F).subtype

theorem residueRootsOfUnityResidueHom_surjective
    [Finite F.residueField] :
    Function.Surjective
      (higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F) := by
  intro y
  rcases higherPrincipalUnitGroup.exists_residueRootsOfUnity_lift
      (F := F) y with
    ⟨u, hu, hres⟩
  exact ⟨⟨u, hu⟩, hres⟩

theorem residueRootPolynomial_isRoot_of_mem
    [Finite F.residueField] {u : F.valuationSubringˣ}
    (hu : u ∈ higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    (Polynomial.X ^ (Nat.card F.residueField - 1) - 1 :
        Polynomial F.valuationSubring).IsRoot
      (u : F.valuationSubring) := by
  rw [mem_rootsOfUnity] at hu
  have hpow :
      (u : F.valuationSubring) ^ (Nat.card F.residueField - 1) = 1 := by
    have hunit :=
      congrArg (fun z : F.valuationSubringˣ => (z : F.valuationSubring)) hu
    simpa using hunit
  exact Polynomial.IsRoot.def.mpr (by
    simp [Polynomial.eval_sub, hpow])

theorem residueRootPolynomial_derivative_eval_isUnit
    [Finite F.residueField] (u : F.valuationSubringˣ) :
    IsUnit
      (((Polynomial.X ^ (Nat.card F.residueField - 1) - 1 :
          Polynomial F.valuationSubring).derivative).eval
        (u : F.valuationSubring)) := by
  let n := Nat.card F.residueField - 1
  let f : Polynomial F.valuationSubring := Polynomial.X ^ n - 1
  have hres :
      F.residueMap (f.derivative.eval (u : F.valuationSubring)) =
        ((f.map F.residueMap).derivative).eval
          (F.residueMap (u : F.valuationSubring)) := by
    calc
      F.residueMap (f.derivative.eval (u : F.valuationSubring)) =
          (f.derivative.map F.residueMap).eval
            (F.residueMap (u : F.valuationSubring)) := by
        exact (Polynomial.eval_map_apply (f := F.residueMap)
          (p := f.derivative) (u : F.valuationSubring)).symm
      _ = ((f.map F.residueMap).derivative).eval
          (F.residueMap (u : F.valuationSubring)) := by
        rw [Polynomial.derivative_map]
  have hsimple :
      ((f.map F.residueMap).derivative).eval
          (F.residueMap (u : F.valuationSubring)) ≠ 0 := by
    simpa [f, n, higherPrincipalUnitGroup.residueUnitHom] using
      higherPrincipalUnitGroup.residueRootPolynomial_derivative_eval_ne_zero
        (F := F) (higherPrincipalUnitGroup.residueUnitHom F u)
  exact
    (F.residue_ne_zero_iff_isUnit
      (f.derivative.eval (u : F.valuationSubring))).1
      (by
        rw [hres]
        exact hsimple)

theorem residueRootsOfUnityResidueHom_injective
    [Finite F.residueField] :
    Function.Injective
      (higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F) := by
  intro x y hxy
  let n := Nat.card F.residueField - 1
  let f : Polynomial F.valuationSubring := Polynomial.X ^ n - 1
  have hxroot :
      f.IsRoot ((x : F.valuationSubringˣ) : F.valuationSubring) := by
    dsimp [f, n]
    exact
      higherPrincipalUnitGroup.residueRootPolynomial_isRoot_of_mem
        (F := F) x.property
  have hyroot :
      f.IsRoot ((y : F.valuationSubringˣ) : F.valuationSubring) := by
    dsimp [f, n]
    exact
      higherPrincipalUnitGroup.residueRootPolynomial_isRoot_of_mem
        (F := F) y.property
  have hres :
      F.residueMap ((y : F.valuationSubringˣ) : F.valuationSubring) =
        F.residueMap ((x : F.valuationSubringˣ) : F.valuationSubring) := by
    have hval :=
      congrArg (fun z : F.residueFieldˣ => (z : F.residueField)) hxy
    simpa [higherPrincipalUnitGroup.residueRootsOfUnityResidueHom,
      higherPrincipalUnitGroup.residueUnitHom] using hval.symm
  have hderiv :
      IsUnit
        (f.derivative.eval
          ((x : F.valuationSubringˣ) : F.valuationSubring)) := by
    dsimp [f, n]
    exact
      higherPrincipalUnitGroup.residueRootPolynomial_derivative_eval_isUnit
        (F := F) (x : F.valuationSubringˣ)
  have hring :
      ((y : F.valuationSubringˣ) : F.valuationSubring) =
        ((x : F.valuationSubringˣ) : F.valuationSubring) :=
    F.toHenselianDVF.eq_of_isRoot_of_isRoot_of_residue_eq_of_derivative_isUnit
      (f := f) hxroot hyroot hres hderiv
  apply Subtype.ext
  apply Units.ext
  exact hring.symm

theorem residueRootsOfUnityResidueHom_bijective
    [Finite F.residueField] :
    Function.Bijective
      (higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F) :=
  ⟨higherPrincipalUnitGroup.residueRootsOfUnityResidueHom_injective F,
    higherPrincipalUnitGroup.residueRootsOfUnityResidueHom_surjective F⟩

noncomputable def residueRootsOfUnityEquivResidueFieldUnits
    [Finite F.residueField] :
    higherPrincipalUnitGroup.residueRootsOfUnityGroup F ≃*
      F.residueFieldˣ :=
  MulEquiv.ofBijective
    (higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F)
    (higherPrincipalUnitGroup.residueRootsOfUnityResidueHom_bijective F)

@[simp] theorem residueRootsOfUnityEquivResidueFieldUnits_apply
    [Finite F.residueField]
    (u : higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F u =
      higherPrincipalUnitGroup.residueUnitHom F u :=
  rfl
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.TeichmullerLift
section
namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

noncomputable def residueTeichmullerLift [Finite F.residueField] :
    F.residueField → F.valuationSubring :=
  fun y =>
    letI := Classical.decEq F.residueField
    if hy : y = 0 then
      0
    else
      (((higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F).symm
          (Units.mk0 y hy) :
        higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
        F.valuationSubringˣ)

@[simp] theorem residueTeichmullerLift_zero [Finite F.residueField] :
    higherPrincipalUnitGroup.residueTeichmullerLift F 0 = 0 := by
  simp [higherPrincipalUnitGroup.residueTeichmullerLift]

@[simp] theorem residueTeichmullerLift_one [Finite F.residueField] :
    higherPrincipalUnitGroup.residueTeichmullerLift F 1 = 1 := by
  let e :=
    higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F
  have hone : (1 : F.residueField) ≠ 0 := one_ne_zero
  have hroot :
      e.symm (Units.mk0 (1 : F.residueField) hone) = 1 := by
    apply e.injective
    simp [e]
  have hunit :
      ((e.symm (Units.mk0 (1 : F.residueField) hone) :
          higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
          F.valuationSubringˣ) = 1 := by
    simp
  simp [higherPrincipalUnitGroup.residueTeichmullerLift, hone]

theorem residueMap_residueTeichmullerLift [Finite F.residueField]
    (y : F.residueField) :
    F.residueMap (higherPrincipalUnitGroup.residueTeichmullerLift F y) = y := by
  classical
  by_cases hy : y = 0
  · simp [higherPrincipalUnitGroup.residueTeichmullerLift, hy]
  · let e :=
      higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F
    have hroot :
        higherPrincipalUnitGroup.residueUnitHom F
            (((e.symm (Units.mk0 y hy) :
              higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
              F.valuationSubringˣ)) =
          Units.mk0 y hy := by
      change e (e.symm (Units.mk0 y hy)) = Units.mk0 y hy
      simp
    have hval :=
      congrArg (fun u : F.residueFieldˣ => (u : F.residueField)) hroot
    simpa [higherPrincipalUnitGroup.residueTeichmullerLift, hy, e,
      higherPrincipalUnitGroup.residueUnitHom] using hval

theorem residueTeichmullerLift_mul [Finite F.residueField]
    (x y : F.residueField) :
    higherPrincipalUnitGroup.residueTeichmullerLift F (x * y) =
      higherPrincipalUnitGroup.residueTeichmullerLift F x *
        higherPrincipalUnitGroup.residueTeichmullerLift F y := by
  classical
  by_cases hx : x = 0
  · simp [higherPrincipalUnitGroup.residueTeichmullerLift, hx]
  by_cases hy : y = 0
  · simp [higherPrincipalUnitGroup.residueTeichmullerLift, hy]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  let e :=
    higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F
  have hroot :
      e.symm (Units.mk0 (x * y) hxy) =
        e.symm (Units.mk0 x hx) * e.symm (Units.mk0 y hy) := by
    apply e.injective
    apply Units.ext
    simp [e]
  have hunit :
      ((e.symm (Units.mk0 (x * y) hxy) :
          higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
          F.valuationSubringˣ) =
        ((e.symm (Units.mk0 x hx) :
            higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
            F.valuationSubringˣ) *
          ((e.symm (Units.mk0 y hy) :
            higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
            F.valuationSubringˣ) := by
    simp
  simp [higherPrincipalUnitGroup.residueTeichmullerLift, hx, hy, hxy]

theorem residueTeichmullerLift_pow_card [Finite F.residueField]
    (y : F.residueField) :
    higherPrincipalUnitGroup.residueTeichmullerLift F y ^
        Nat.card F.residueField =
      higherPrincipalUnitGroup.residueTeichmullerLift F y := by
  classical
  let := Fintype.ofFinite F.residueField
  have hcard_pos : 0 < Nat.card F.residueField := by
    simpa [Nat.card_eq_fintype_card] using
      (Fintype.card_pos : 0 < Fintype.card F.residueField)
  by_cases hy : y = 0
  · simp [higherPrincipalUnitGroup.residueTeichmullerLift, hy]
  · let u : higherPrincipalUnitGroup.residueRootsOfUnityGroup F :=
      (higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F).symm
        (Units.mk0 y hy)
    have hpowUnits :
        (u : F.valuationSubringˣ) ^
            (Nat.card F.residueField - 1) = 1 :=
      u.property
    have hpowRing :
        ((u : F.valuationSubringˣ) : F.valuationSubring) ^
            (Nat.card F.residueField - 1) = 1 := by
      simpa using
        congrArg (fun z : F.valuationSubringˣ => (z : F.valuationSubring))
          hpowUnits
    have hpow :
        ((u : F.valuationSubringˣ) : F.valuationSubring) ^
            Nat.card F.residueField =
          ((u : F.valuationSubringˣ) : F.valuationSubring) := by
      calc
        ((u : F.valuationSubringˣ) : F.valuationSubring) ^
            Nat.card F.residueField =
            ((u : F.valuationSubringˣ) : F.valuationSubring) ^
              ((Nat.card F.residueField - 1) + 1) := by
              rw [Nat.sub_one_add_one_eq_of_pos hcard_pos]
        _ =
            ((u : F.valuationSubringˣ) : F.valuationSubring) ^
              (Nat.card F.residueField - 1) *
            ((u : F.valuationSubringˣ) : F.valuationSubring) := by
              rw [pow_succ]
        _ = ((u : F.valuationSubringˣ) : F.valuationSubring) := by
              rw [hpowRing, one_mul]
    simpa [higherPrincipalUnitGroup.residueTeichmullerLift, hy, u] using hpow

theorem residueTeichmullerLift_isRoot_X_pow_card_sub_X
    [Finite F.residueField] (y : F.residueField) :
    (Polynomial.X ^ Nat.card F.residueField - Polynomial.X :
        Polynomial F.valuationSubring).IsRoot
      (higherPrincipalUnitGroup.residueTeichmullerLift F y) := by
  rw [Polynomial.IsRoot.def]
  simp [Polynomial.eval_sub,
    higherPrincipalUnitGroup.residueTeichmullerLift_pow_card]

theorem residueTeichmullerRootPolynomial_derivative_eval_isUnit_of_charP
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (y : F.residueField) :
    IsUnit
      (((Polynomial.X ^ Nat.card F.residueField - Polynomial.X :
          Polynomial F.valuationSubring).derivative).eval
        (higherPrincipalUnitGroup.residueTeichmullerLift F y)) := by
  have hp_dvd_card : p ∣ Nat.card F.residueField := by
    rw [hcard]
    exact dvd_pow_self p n.ne_zero
  have hcard_cast :
      ((Nat.card F.residueField : ℕ) : F.valuationSubring) = 0 :=
    (CharP.cast_eq_zero_iff F.valuationSubring p
      (Nat.card F.residueField)).2 hp_dvd_card
  have hderiv :
      ((Polynomial.X ^ Nat.card F.residueField - Polynomial.X :
          Polynomial F.valuationSubring).derivative).eval
        (higherPrincipalUnitGroup.residueTeichmullerLift F y) = -1 := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, hcard_cast]
  rw [hderiv]
  exact isUnit_neg_one

theorem residueTeichmullerLift_add_of_charP [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (x y : F.residueField) :
    higherPrincipalUnitGroup.residueTeichmullerLift F (x + y) =
      higherPrincipalUnitGroup.residueTeichmullerLift F x +
        higherPrincipalUnitGroup.residueTeichmullerLift F y := by
  let f : Polynomial F.valuationSubring :=
    Polynomial.X ^ Nat.card F.residueField - Polynomial.X
  let a : F.valuationSubring :=
    higherPrincipalUnitGroup.residueTeichmullerLift F (x + y)
  let b : F.valuationSubring :=
    higherPrincipalUnitGroup.residueTeichmullerLift F x +
      higherPrincipalUnitGroup.residueTeichmullerLift F y
  have ha : f.IsRoot a := by
    simpa [f, a] using
      higherPrincipalUnitGroup.residueTeichmullerLift_isRoot_X_pow_card_sub_X
        (F := F) (x + y)
  have hb : f.IsRoot b := by
    rw [Polynomial.IsRoot.def]
    have hxpow :=
      higherPrincipalUnitGroup.residueTeichmullerLift_pow_card (F := F) x
    have hypow :=
      higherPrincipalUnitGroup.residueTeichmullerLift_pow_card (F := F) y
    have hfresh :
        b ^ (p ^ (n : ℕ)) =
          higherPrincipalUnitGroup.residueTeichmullerLift F x ^
              (p ^ (n : ℕ)) +
            higherPrincipalUnitGroup.residueTeichmullerLift F y ^
              (p ^ (n : ℕ)) := by
      simpa [b] using add_pow_char_pow
          (higherPrincipalUnitGroup.residueTeichmullerLift F x)
          (higherPrincipalUnitGroup.residueTeichmullerLift F y)
          p (n : ℕ)
    have hxpow' :
        higherPrincipalUnitGroup.residueTeichmullerLift F x ^
            (p ^ (n : ℕ)) =
          higherPrincipalUnitGroup.residueTeichmullerLift F x := by
      simpa [hcard] using hxpow
    have hypow' :
        higherPrincipalUnitGroup.residueTeichmullerLift F y ^
            (p ^ (n : ℕ)) =
          higherPrincipalUnitGroup.residueTeichmullerLift F y := by
      simpa [hcard] using hypow
    have hbpow : b ^ Nat.card F.residueField = b := by
      rw [hcard, hfresh]
      rw [hxpow', hypow']
    simp [f, b, Polynomial.eval_sub, hbpow]
  have hres : F.residueMap b = F.residueMap a := by
    simp [a, b, map_add,
      higherPrincipalUnitGroup.residueMap_residueTeichmullerLift]
  have hderiv : IsUnit (f.derivative.eval a) := by
    simpa [f, a] using
      higherPrincipalUnitGroup.residueTeichmullerRootPolynomial_derivative_eval_isUnit_of_charP
        (F := F) p hcard (x + y)
  have hba : b = a :=
    F.toHenselianDVF.eq_of_isRoot_of_isRoot_of_residue_eq_of_derivative_isUnit
      (f := f) ha hb hres hderiv
  simpa [a, b] using hba.symm

noncomputable def residueTeichmullerRingHomOfCharP
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ)) :
    F.residueField →+* F.valuationSubring where
  toFun := higherPrincipalUnitGroup.residueTeichmullerLift F
  map_zero' := by
    exact higherPrincipalUnitGroup.residueTeichmullerLift_zero (F := F)
  map_one' := by
    exact higherPrincipalUnitGroup.residueTeichmullerLift_one (F := F)
  map_mul' := fun x y =>
    higherPrincipalUnitGroup.residueTeichmullerLift_mul (F := F) x y
  map_add' := fun x y =>
    higherPrincipalUnitGroup.residueTeichmullerLift_add_of_charP
      (F := F) p hcard x y

@[simp] theorem residueTeichmullerRingHomOfCharP_apply
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (x : F.residueField) :
    higherPrincipalUnitGroup.residueTeichmullerRingHomOfCharP
        (F := F) p hcard x =
      higherPrincipalUnitGroup.residueTeichmullerLift F x :=
  rfl

theorem residueMap_comp_residueTeichmullerRingHomOfCharP
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ)) :
    F.residueMap.comp
        (higherPrincipalUnitGroup.residueTeichmullerRingHomOfCharP
          (F := F) p hcard) =
      RingHom.id F.residueField := by
  ext x
  exact higherPrincipalUnitGroup.residueMap_residueTeichmullerLift
    (F := F) x

noncomputable def residueTeichmullerFieldHomOfCharP
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ)) :
    F.residueField →+* K :=
  F.valuation.valuationSubring.subtype.comp
    (higherPrincipalUnitGroup.residueTeichmullerRingHomOfCharP
      (F := F) p hcard)

@[simp] theorem residueTeichmullerFieldHomOfCharP_apply
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (x : F.residueField) :
    higherPrincipalUnitGroup.residueTeichmullerFieldHomOfCharP
        (F := F) p hcard x =
      (higherPrincipalUnitGroup.residueTeichmullerLift F x : K) :=
  rfl
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.TeichmullerDecomposition
section
namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

def residueRootsTimesPrincipalUnitMulHom
    [Finite F.residueField] :
    higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
        higherPrincipalUnitGroup F 1 →*
      F.valuationSubringˣ where
  toFun z := (z.1 : F.valuationSubringˣ) * (z.2 : F.valuationSubringˣ)
  map_one' := by
    simp
  map_mul' := by
    intro x y
    simp [mul_left_comm, mul_comm]

theorem residueRootsTimesPrincipalUnitMulHom_surjective
    [Finite F.residueField] :
    Function.Surjective
      (higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom F) := by
  intro u
  rcases higherPrincipalUnitGroup.residueRootsOfUnityResidueHom_surjective
      (F := F) (higherPrincipalUnitGroup.residueUnitHom F u) with
    ⟨zeta, hzeta⟩
  have hzeta' :
      higherPrincipalUnitGroup.residueUnitHom F
          (zeta : F.valuationSubringˣ) =
        higherPrincipalUnitGroup.residueUnitHom F u := by
    simpa [higherPrincipalUnitGroup.residueRootsOfUnityResidueHom] using hzeta
  let p : F.valuationSubringˣ := (zeta : F.valuationSubringˣ)⁻¹ * u
  have hp : p ∈ higherPrincipalUnitGroup F 1 := by
    rw [← higherPrincipalUnitGroup.residueUnitHom_eq_one_iff F p]
    dsimp [p]
    rw [map_mul, map_inv, hzeta']
    simp
  refine ⟨(zeta, ⟨p, hp⟩), ?_⟩
  change (zeta : F.valuationSubringˣ) * p = u
  dsimp [p]
  simp

theorem residueRootsTimesPrincipalUnitMulHom_injective
    [Finite F.residueField] :
    Function.Injective
      (higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom F) := by
  intro x y hxy
  have hxprincipal :
      higherPrincipalUnitGroup.residueUnitHom F
          (x.2 : F.valuationSubringˣ) = 1 :=
    (higherPrincipalUnitGroup.residueUnitHom_eq_one_iff
      F (x.2 : F.valuationSubringˣ)).2 x.2.property
  have hyprincipal :
      higherPrincipalUnitGroup.residueUnitHom F
          (y.2 : F.valuationSubringˣ) = 1 :=
    (higherPrincipalUnitGroup.residueUnitHom_eq_one_iff
      F (y.2 : F.valuationSubringˣ)).2 y.2.property
  have hmul :
      (x.1 : F.valuationSubringˣ) * (x.2 : F.valuationSubringˣ) =
        (y.1 : F.valuationSubringˣ) * (y.2 : F.valuationSubringˣ) := by
    simpa [higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom]
      using hxy
  have hresroot :
      higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F x.1 =
        higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F y.1 := by
    have hres :=
      congrArg (higherPrincipalUnitGroup.residueUnitHom F) hmul
    simpa [higherPrincipalUnitGroup.residueRootsOfUnityResidueHom,
      map_mul, hxprincipal, hyprincipal] using hres
  have hroot :
      x.1 = y.1 :=
    higherPrincipalUnitGroup.residueRootsOfUnityResidueHom_injective
      (F := F) hresroot
  apply Prod.ext
  · exact hroot
  · apply Subtype.ext
    calc
      (x.2 : F.valuationSubringˣ) =
          (x.1 : F.valuationSubringˣ)⁻¹ *
            ((x.1 : F.valuationSubringˣ) *
              (x.2 : F.valuationSubringˣ)) := by
        simp
      _ = (x.1 : F.valuationSubringˣ)⁻¹ *
            ((y.1 : F.valuationSubringˣ) *
              (y.2 : F.valuationSubringˣ)) := by
        rw [hmul]
      _ = (y.1 : F.valuationSubringˣ)⁻¹ *
            ((y.1 : F.valuationSubringˣ) *
              (y.2 : F.valuationSubringˣ)) := by
        rw [hroot]
      _ = (y.2 : F.valuationSubringˣ) := by
        simp

theorem residueRootsTimesPrincipalUnitMulHom_bijective
    [Finite F.residueField] :
    Function.Bijective
      (higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom F) :=
  ⟨higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom_injective F,
    higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom_surjective F⟩

noncomputable def valuationSubringUnitsEquivRootsTimesPrincipalUnits
    [Finite F.residueField] :
    higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
        higherPrincipalUnitGroup F 1 ≃*
      F.valuationSubringˣ :=
  MulEquiv.ofBijective
    (higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom F)
    (higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom_bijective F)

@[simp] theorem valuationSubringUnitsEquivRootsTimesPrincipalUnits_apply
    [Finite F.residueField]
    (z :
      higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
        higherPrincipalUnitGroup F 1) :
    higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
        F z =
      (z.1 : F.valuationSubringˣ) * (z.2 : F.valuationSubringˣ) :=
  rfl

def valuationSubringUnitFieldUnitHom :
    F.valuationSubringˣ →* Kˣ :=
  Units.map F.valuation.valuationSubring.subtype.toMonoidHom

@[simp] theorem coe_valuationSubringUnitFieldUnitHom_apply
    (u : F.valuationSubringˣ) :
    ((higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u : Kˣ) :
        K) =
      (u : F.valuationSubring) :=
  rfl

theorem valuationSubringUnitFieldUnitHom_injective :
    Function.Injective
      (higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F) :=
  by
    change Function.Injective
      (Units.map F.valuation.valuationSubring.subtype.toMonoidHom)
    exact
      Units.map_injective
        F.valuation.valuationSubring.subtype_injective

theorem mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup)
    (y : Kˣ) :
    y ∈ V.zeroSubgroup ↔
      ∃ u : F.valuationSubringˣ,
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y := by
  rw [hzero]
  constructor
  · intro hy
    let a : F.valuation.valuationSubring.unitGroup := ⟨y, hy⟩
    refine ⟨F.valuation.valuationSubring.unitGroupMulEquiv a, ?_⟩
    apply Units.ext
    simp [higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom, a]
  · rintro ⟨u, hu⟩
    rw [← hu]
    simp [higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom]

theorem exists_roots_principalUnit_uniformizer_zpow
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) (x : Kˣ) :
    ∃ ζ : higherPrincipalUnitGroup.residueRootsOfUnityGroup F,
    ∃ p : higherPrincipalUnitGroup F 1,
    ∃ n : ℤ,
      x =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (ζ : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (p : F.valuationSubringˣ) *
          ϖ ^ n := by
  rcases V.exists_zeroSubgroup_mul_uniformizer_zpow hϖ x with
    ⟨u, hu, n, hx⟩
  rcases (hzero u).1 hu with ⟨a, ha⟩
  rcases
      higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom_surjective
        (F := F) a with
    ⟨zp, hzp⟩
  have hunit :
      (zp.1 : F.valuationSubringˣ) * (zp.2 : F.valuationSubringˣ) = a := by
    simpa [higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom]
      using hzp
  refine ⟨zp.1, zp.2, n, ?_⟩
  calc
    x = u * ϖ ^ n := hx
    _ =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F a *
          ϖ ^ n := by
      rw [ha]
    _ =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            ((zp.1 : F.valuationSubringˣ) *
              (zp.2 : F.valuationSubringˣ)) *
          ϖ ^ n := by
      rw [hunit]
    _ =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (zp.1 : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (zp.2 : F.valuationSubringˣ) *
          ϖ ^ n := by
      rw [map_mul]

theorem exists_roots_principalUnit_uniformizer_zpow_of_zeroSubgroup_eq_unitGroup
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) (x : Kˣ) :
    ∃ ζ : higherPrincipalUnitGroup.residueRootsOfUnityGroup F,
    ∃ p : higherPrincipalUnitGroup F 1,
    ∃ n : ℤ,
      x =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (ζ : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (p : F.valuationSubringˣ) *
          ϖ ^ n :=
  higherPrincipalUnitGroup.exists_roots_principalUnit_uniformizer_zpow
    (F := F) V
    (fun y =>
      higherPrincipalUnitGroup.mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
          (F := F) V hzero y)
    hϖ x

theorem roots_principalUnit_uniformizer_zpow_eq_iff
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ)
    (ζ η : higherPrincipalUnitGroup.residueRootsOfUnityGroup F)
    (p q : higherPrincipalUnitGroup F 1) (m n : ℤ) :
    higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (p : F.valuationSubringˣ) *
        ϖ ^ m =
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (η : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (q : F.valuationSubringˣ) *
        ϖ ^ n ↔
      ζ = η ∧ p = q ∧ m = n := by
  have hleft :
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (ζ : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (p : F.valuationSubringˣ) ∈
        V.zeroSubgroup :=
    (hzero _).2
      ⟨(ζ : F.valuationSubringˣ) * (p : F.valuationSubringˣ), by
        rw [map_mul]⟩
  have hright :
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (η : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (q : F.valuationSubringˣ) ∈
        V.zeroSubgroup :=
    (hzero _).2
      ⟨(η : F.valuationSubringˣ) * (q : F.valuationSubringˣ), by
        rw [map_mul]⟩
  constructor
  · intro h
    have hnormal :=
      (V.unit_uniformizer_normal_form_eq_iff hϖ hleft hright).1 h
    rcases hnormal with ⟨hunit, hmn⟩
    have hvaluationUnit :
        (ζ : F.valuationSubringˣ) * (p : F.valuationSubringˣ) =
          (η : F.valuationSubringˣ) * (q : F.valuationSubringˣ) :=
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom_injective
        (F := F)
        (by
          simpa [map_mul] using hunit)
    have hpair :
        (ζ, p) = (η, q) :=
      higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom_injective
        (F := F)
        (by
          simpa [higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom]
            using hvaluationUnit)
    cases hpair
    exact ⟨rfl, rfl, hmn⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem roots_principalUnit_uniformizer_zpow_eq_iff_of_zeroSubgroup_eq_unitGroup
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ)
    (ζ η : higherPrincipalUnitGroup.residueRootsOfUnityGroup F)
    (p q : higherPrincipalUnitGroup F 1) (m n : ℤ) :
    higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (p : F.valuationSubringˣ) *
        ϖ ^ m =
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (η : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (q : F.valuationSubringˣ) *
        ϖ ^ n ↔
      ζ = η ∧ p = q ∧ m = n :=
  higherPrincipalUnitGroup.roots_principalUnit_uniformizer_zpow_eq_iff
    (F := F) V
    (fun y =>
      higherPrincipalUnitGroup.mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
        (F := F) V hzero y)
    hϖ ζ η p q m n

abbrev fieldUnitDecompositionFactors [Finite F.residueField] :
    Type u :=
  (higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
      higherPrincipalUnitGroup F 1) × Multiplicative ℤ

noncomputable def rootsPrincipalUnitUniformizerMulHom
    [Finite F.residueField] (ϖ : Kˣ) :
    higherPrincipalUnitGroup.fieldUnitDecompositionFactors F →* Kˣ where
  toFun z :=
    higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
        (z.1.1 : F.valuationSubringˣ) *
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
        (z.1.2 : F.valuationSubringˣ) *
      ϖ ^ Multiplicative.toAdd z.2
  map_one' := by
    simp
  map_mul' := by
    intro x y
    simp [higherPrincipalUnitGroup.fieldUnitDecompositionFactors,
      mul_assoc, mul_left_comm, mul_comm, zpow_add]

@[simp] theorem rootsPrincipalUnitUniformizerMulHom_apply
    [Finite F.residueField] (ϖ : Kˣ)
    (z : higherPrincipalUnitGroup.fieldUnitDecompositionFactors F) :
    higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ z =
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (z.1.1 : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (z.1.2 : F.valuationSubringˣ) *
        ϖ ^ Multiplicative.toAdd z.2 :=
  rfl

theorem rootsPrincipalUnitUniformizerMulHom_surjective
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) :
    Function.Surjective
      (higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ) := by
  intro x
  rcases
      higherPrincipalUnitGroup.exists_roots_principalUnit_uniformizer_zpow
        (F := F) V hzero hϖ x with
    ⟨ζ, p, n, hx⟩
  refine ⟨((ζ, p), Multiplicative.ofAdd n), ?_⟩
  exact hx.symm

theorem rootsPrincipalUnitUniformizerMulHom_injective
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) :
    Function.Injective
      (higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ) := by
  rintro ⟨⟨ζ, p⟩, m⟩ ⟨⟨η, q⟩, n⟩ h
  have hmul :
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (ζ : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (p : F.valuationSubringˣ) *
          ϖ ^ Multiplicative.toAdd m =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (η : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (q : F.valuationSubringˣ) *
          ϖ ^ Multiplicative.toAdd n := by
    exact h
  have hdecomp :=
    (higherPrincipalUnitGroup.roots_principalUnit_uniformizer_zpow_eq_iff
      (F := F) V hzero hϖ ζ η p q
        (Multiplicative.toAdd m) (Multiplicative.toAdd n)).1 hmul
  rcases hdecomp with ⟨hζη, hpq, hmn⟩
  have hmn' : m = n :=
    Multiplicative.toAdd.injective hmn
  simp [hζη, hpq, hmn']

theorem rootsPrincipalUnitUniformizerMulHom_bijective
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) :
    Function.Bijective
      (higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ) :=
  ⟨higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom_injective
      (F := F) V hzero hϖ,
    higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom_surjective
      (F := F) V hzero hϖ⟩

noncomputable def fieldUnitsEquivRootsPrincipalUnitsUniformizer
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) :
    higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ :=
  MulEquiv.ofBijective
    (higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ)
    (higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom_bijective
      (F := F) V hzero hϖ)

@[simp] theorem fieldUnitsEquivRootsPrincipalUnitsUniformizer_apply
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ)
    (z : higherPrincipalUnitGroup.fieldUnitDecompositionFactors F) :
    higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer
        (F := F) V hzero hϖ z =
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (z.1.1 : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (z.1.2 : F.valuationSubringˣ) *
        ϖ ^ Multiplicative.toAdd z.2 :=
  rfl

noncomputable def fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_zeroSubgroup_eq_unitGroup
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) :
    higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ :=
  higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer
    (F := F) V
    (fun y =>
      higherPrincipalUnitGroup.mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
        (F := F) V hzero y)
    hϖ
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.Core
section
namespace LocalFieldTheory

open ValuationTheory

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

namespace higherPrincipalUnitGroup

open ValuationTheory.DiscreteValuationField.DVF

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

theorem unitsModOne_mk_eq_iff_residueUnitHom_eq
    (u v : F.valuationSubringˣ) :
    QuotientGroup.mk' (higherPrincipalUnitGroup F 1) u =
        QuotientGroup.mk' (higherPrincipalUnitGroup F 1) v ↔
      higherPrincipalUnitGroup.residueUnitHom F u =
        higherPrincipalUnitGroup.residueUnitHom F v := by
  constructor
  · intro h
    have h' := congrArg
      (higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits F) h
    rw [higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits_mk,
      higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits_mk] at h'
    exact h'
  · intro h
    apply (higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits F).injective
    rw [higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits_mk,
      higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits_mk]
    exact h

theorem unitsModOne_mk_eq_iff_residue_eq
    (u v : F.valuationSubringˣ) :
    QuotientGroup.mk' (higherPrincipalUnitGroup F 1) u =
        QuotientGroup.mk' (higherPrincipalUnitGroup F 1) v ↔
      F.residueMap (u : F.valuationSubring) =
        F.residueMap (v : F.valuationSubring) := by
  rw [higherPrincipalUnitGroup.unitsModOne_mk_eq_iff_residueUnitHom_eq F u v,
    higherPrincipalUnitGroup.residueUnitHom_eq_iff_residue_eq F u v]

noncomputable def quotientMaximalIdealPowRingEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) :
    F.valuationSubring ⧸ F.maximalIdeal ^ n ≃+*
      F.valuationSubring ⧸ F.maximalIdeal ^ n := by
  let r := valuationSubringRingEquivOfPreserves F e hmem
  have hmax :
      F.maximalIdeal.map
          (r : F.valuationSubring →+* F.valuationSubring) =
        F.maximalIdeal :=
    IsLocalRing.map_ringEquiv_maximalIdeal r
  have hpow :
      F.maximalIdeal ^ n =
        (F.maximalIdeal ^ n).map
          (r : F.valuationSubring →+* F.valuationSubring) := by
    rw [Ideal.map_pow, hmax]
  exact
    Ideal.quotientEquiv (F.maximalIdeal ^ n) (F.maximalIdeal ^ n) r
      hpow

@[simp] theorem quotientMaximalIdealPowRingEquivOfPreserves_mk
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) (x : F.valuationSubring) :
    quotientMaximalIdealPowRingEquivOfPreserves F e hmem n
        (Ideal.Quotient.mk (F.maximalIdeal ^ n) x) =
      Ideal.Quotient.mk (F.maximalIdeal ^ n)
        (valuationSubringRingEquivOfPreserves F e hmem x) := by
  let r := valuationSubringRingEquivOfPreserves F e hmem
  have hmax :
      F.maximalIdeal.map
          (r : F.valuationSubring →+* F.valuationSubring) =
        F.maximalIdeal :=
    IsLocalRing.map_ringEquiv_maximalIdeal r
  have hpow :
      F.maximalIdeal ^ n =
        (F.maximalIdeal ^ n).map
          (r : F.valuationSubring →+* F.valuationSubring) := by
    rw [Ideal.map_pow, hmax]
  exact
    Ideal.quotientEquiv_mk (F.maximalIdeal ^ n) (F.maximalIdeal ^ n) r
      hpow x

def quotientUnitHom (n : ℕ) :
    F.valuationSubringˣ →*
      (F.valuationSubring ⧸ F.maximalIdeal ^ n)ˣ :=
  Units.map (Ideal.Quotient.mk (F.maximalIdeal ^ n))

@[simp] theorem quotientUnitHom_apply (n : ℕ) (u : F.valuationSubringˣ) :
    ((higherPrincipalUnitGroup.quotientUnitHom F n u :
        (F.valuationSubring ⧸ F.maximalIdeal ^ n)ˣ) :
      F.valuationSubring ⧸ F.maximalIdeal ^ n) =
      Ideal.Quotient.mk (F.maximalIdeal ^ n) (u : F.valuationSubring) :=
  rfl

theorem quotientUnitHom_valuationSubringUnitEquivOfPreserves
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (n : ℕ) (u : F.valuationSubringˣ) :
    Units.map
        (quotientMaximalIdealPowRingEquivOfPreserves F e hmem n).toMonoidHom
        (higherPrincipalUnitGroup.quotientUnitHom F n u) =
      higherPrincipalUnitGroup.quotientUnitHom F n
        (valuationSubringUnitEquivOfPreserves F e hmem u) := by
  apply Units.ext
  simp [higherPrincipalUnitGroup.quotientUnitHom_apply,
    valuationSubringUnitEquivOfPreserves_apply]

theorem quotientUnitHom_ker_eq (n : ℕ) :
    (higherPrincipalUnitGroup.quotientUnitHom F n).ker =
      higherPrincipalUnitGroup F n := by
  ext u
  rw [MonoidHom.mem_ker, higherPrincipalUnitGroup.mem_iff]
  constructor
  · intro hu
    have hval := congrArg
      (fun z : (F.valuationSubring ⧸ F.maximalIdeal ^ n)ˣ =>
        (z : F.valuationSubring ⧸ F.maximalIdeal ^ n)) hu
    change
      Ideal.Quotient.mk (F.maximalIdeal ^ n) (u : F.valuationSubring) =
        1 at hval
    have hmk :
        Ideal.Quotient.mk (F.maximalIdeal ^ n) (u : F.valuationSubring) =
          Ideal.Quotient.mk (F.maximalIdeal ^ n)
            (1 : F.valuationSubring) := by
      simpa using hval
    exact
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := F.maximalIdeal ^ n) (u : F.valuationSubring)
        (1 : F.valuationSubring)).1 hmk
  · intro hu
    apply Units.ext
    change
      Ideal.Quotient.mk (F.maximalIdeal ^ n) (u : F.valuationSubring) =
        1
    simpa using
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := F.maximalIdeal ^ n) (u : F.valuationSubring)
        (1 : F.valuationSubring)).2 hu

noncomputable def unitsModHigherPrincipalUnitGroupEquivRange (n : ℕ) :
    F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n ≃*
      (higherPrincipalUnitGroup.quotientUnitHom F n).range :=
  (QuotientGroup.quotientMulEquivOfEq
    (higherPrincipalUnitGroup.quotientUnitHom_ker_eq F n).symm).trans
    (QuotientGroup.quotientKerEquivRange
      (higherPrincipalUnitGroup.quotientUnitHom F n))

theorem quotientUnitHom_surjective_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (higherPrincipalUnitGroup.quotientUnitHom F n) := by
  intro y
  obtain ⟨a, ha⟩ :=
    Ideal.Quotient.mk_surjective
      (((y : (F.valuationSubring ⧸ F.maximalIdeal ^ n)ˣ) :
        F.valuationSubring ⧸ F.maximalIdeal ^ n))
  have ha_unit : IsUnit a := by
    by_contra hnot
    have ha_mem : a ∈ F.maximalIdeal := by
      rw [IsLocalRing.mem_maximalIdeal]
      exact (mem_nonunits_iff).2 hnot
    obtain ⟨b, hb⟩ :=
      Ideal.Quotient.mk_surjective
        (((y⁻¹ : (F.valuationSubring ⧸ F.maximalIdeal ^ n)ˣ) :
          F.valuationSubring ⧸ F.maximalIdeal ^ n))
    have habq :
        Ideal.Quotient.mk (F.maximalIdeal ^ n) (a * b) =
          (1 : F.valuationSubring ⧸ F.maximalIdeal ^ n) := by
      calc
        Ideal.Quotient.mk (F.maximalIdeal ^ n) (a * b) =
            Ideal.Quotient.mk (F.maximalIdeal ^ n) a *
              Ideal.Quotient.mk (F.maximalIdeal ^ n) b := by simp
        _ = ((y : (F.valuationSubring ⧸ F.maximalIdeal ^ n)ˣ) :
              F.valuationSubring ⧸ F.maximalIdeal ^ n) *
              ((y⁻¹ : (F.valuationSubring ⧸ F.maximalIdeal ^ n)ˣ) :
                F.valuationSubring ⧸ F.maximalIdeal ^ n) := by
              rw [ha, hb]
        _ = 1 := by simp
    have hdiff_pow : a * b - 1 ∈ F.maximalIdeal ^ n := by
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := F.maximalIdeal ^ n) (a * b) (1 : F.valuationSubring)).1
        (by simpa using habq)
    have hn0 : n ≠ 0 := by omega
    have hdiff_max : a * b - 1 ∈ F.maximalIdeal :=
      Ideal.pow_le_self hn0 hdiff_pow
    have hab_mem : a * b ∈ F.maximalIdeal :=
      F.maximalIdeal.mul_mem_right b ha_mem
    have hone : (1 : F.valuationSubring) ∈ F.maximalIdeal := by
      have hsub : a * b - (a * b - 1) ∈ F.maximalIdeal :=
        F.maximalIdeal.sub_mem hab_mem hdiff_max
      simp at hsub
    exact (IsLocalRing.maximalIdeal.isMaximal F.valuationSubring).isPrime.one_notMem hone
  rcases ha_unit with ⟨u, rfl⟩
  refine ⟨u, ?_⟩
  apply Units.ext
  simpa [higherPrincipalUnitGroup.quotientUnitHom_apply] using ha

noncomputable def unitsModHigherPrincipalUnitGroupEquivQuotientUnits
    (n : ℕ) (hn : 1 ≤ n) :
    F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n ≃*
      (F.valuationSubring ⧸ F.maximalIdeal ^ n)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq
    (higherPrincipalUnitGroup.quotientUnitHom_ker_eq F n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (higherPrincipalUnitGroup.quotientUnitHom F n)
      (higherPrincipalUnitGroup.quotientUnitHom_surjective_of_pos F hn))

theorem maximalIdeal_fg :
    F.maximalIdeal.FG := by
  rcases F.exists_uniformizer with ⟨pi, hpi⟩
  refine ⟨{pi}, ?_⟩
  simpa using (F.maximalIdeal_eq_span_uniformizer hpi).symm

theorem finite_quotient_maximalIdeal_pow_of_finite_residue
    [Finite F.residueField] (n : ℕ) :
    Finite (F.valuationSubring ⧸ F.maximalIdeal ^ n) := by
  have : Finite (F.valuationSubring ⧸ F.maximalIdeal) := by
    change Finite F.residueField
    infer_instance
  exact Ideal.finite_quotient_pow
    (I := F.maximalIdeal) (higherPrincipalUnitGroup.maximalIdeal_fg F) n

theorem finite_unitsModHigherPrincipalUnitGroup_of_finite_residue
    [Finite F.residueField] (n : ℕ) :
    Finite (F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n) := by
  have : Finite (F.valuationSubring ⧸ F.maximalIdeal ^ n) :=
    higherPrincipalUnitGroup.finite_quotient_maximalIdeal_pow_of_finite_residue
      F n
  exact
    Finite.of_equiv
      ((higherPrincipalUnitGroup.quotientUnitHom F n).range)
      (higherPrincipalUnitGroup.unitsModHigherPrincipalUnitGroupEquivRange F n).symm

noncomputable instance quotientMaximalIdealPowFinite
    [Finite F.residueField] (n : ℕ) :
    Finite (F.valuationSubring ⧸ F.maximalIdeal ^ n) :=
  higherPrincipalUnitGroup.finite_quotient_maximalIdeal_pow_of_finite_residue F n

noncomputable instance unitsModHigherPrincipalUnitGroupFinite
    [Finite F.residueField] (n : ℕ) :
    Finite (F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n) :=
  higherPrincipalUnitGroup.finite_unitsModHigherPrincipalUnitGroup_of_finite_residue
    F n

theorem card_unitsModHigherPrincipalUnitGroup_eq_quotientUnits
    [Finite F.residueField] (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n) =
      Nat.card ((F.valuationSubring ⧸ F.maximalIdeal ^ n)ˣ) := by
  exact Nat.card_congr
    (higherPrincipalUnitGroup.unitsModHigherPrincipalUnitGroupEquivQuotientUnits
      F n hn).toEquiv

theorem finite_principalUnitSubquotient_of_finite_residue
    [Finite F.residueField] (m n : ℕ) :
    Finite (higherPrincipalUnitGroup F m ⧸
      (higherPrincipalUnitGroup F n).subgroupOf
        (higherPrincipalUnitGroup F m)) := by
  let : Finite
      (F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n) := by
    exact
      higherPrincipalUnitGroup.finite_unitsModHigherPrincipalUnitGroup_of_finite_residue
        F n
  let f : higherPrincipalUnitGroup F m →*
      F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n :=
    (QuotientGroup.mk' (higherPrincipalUnitGroup F n)).comp
      (higherPrincipalUnitGroup F m).subtype
  have hker : f.ker =
      (higherPrincipalUnitGroup F n).subgroupOf
        (higherPrincipalUnitGroup F m) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    change QuotientGroup.mk' (higherPrincipalUnitGroup F n)
        (x : F.valuationSubringˣ) = 1 ↔
      (x : F.valuationSubringˣ) ∈ higherPrincipalUnitGroup F n
    exact QuotientGroup.eq_one_iff
      (N := higherPrincipalUnitGroup F n) (x : F.valuationSubringˣ)
  let e : (higherPrincipalUnitGroup F m ⧸
      (higherPrincipalUnitGroup F n).subgroupOf
        (higherPrincipalUnitGroup F m)) ≃* f.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivRange f)
  exact Finite.of_equiv f.range e.symm

noncomputable instance principalUnitSubquotientFinite
    [Finite F.residueField] (m n : ℕ) :
    Finite (higherPrincipalUnitGroup F m ⧸
      (higherPrincipalUnitGroup F n).subgroupOf
        (higherPrincipalUnitGroup F m)) :=
  higherPrincipalUnitGroup.finite_principalUnitSubquotient_of_finite_residue
    F m n

def toPrincipalUnitFiltration :
    AntitoneSubgroupFiltration F.valuationSubringˣ where
  subgroup := higherPrincipalUnitGroup F
  antitone := fun h => higherPrincipalUnitGroup.antitone F h

@[simp] theorem toPrincipalUnitFiltration_subgroup (n : ℕ) :
    (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).subgroup n =
      higherPrincipalUnitGroup F n :=
  rfl

noncomputable instance toPrincipalUnitFiltrationPrincipalUnitSubquotientFinite
    [Finite F.residueField] (m n : ℕ) :
    Finite
      ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubquotient
        m n) := by
  let U := higherPrincipalUnitGroup.toPrincipalUnitFiltration F
  exact Finite.of_equiv
    (higherPrincipalUnitGroup F m ⧸
      (higherPrincipalUnitGroup F n).subgroupOf
        (higherPrincipalUnitGroup F m))
    (U.principalUnitSubquotientConcreteEquiv m n).symm.toEquiv

def principalUnitSuccQuot (n : ℕ) : Type u :=
  higherPrincipalUnitGroup F n ⧸
    (higherPrincipalUnitGroup F (n + 1)).subgroupOf (higherPrincipalUnitGroup F n)

instance principalUnitSuccQuotCommGroup (n : ℕ) :
    CommGroup (higherPrincipalUnitGroup.principalUnitSuccQuot F n) := by
  change CommGroup
    (higherPrincipalUnitGroup F n ⧸
      (higherPrincipalUnitGroup F (n + 1)).subgroupOf
        (higherPrincipalUnitGroup F n))
  infer_instance

def principalUnitSuccQuotConcreteEquiv (n : ℕ) :
    higherPrincipalUnitGroup.principalUnitSuccQuot F n ≃*
      (higherPrincipalUnitGroup F n ⧸
        (higherPrincipalUnitGroup F (n + 1)).subgroupOf
          (higherPrincipalUnitGroup F n)) := by
  change
    (higherPrincipalUnitGroup F n ⧸
      (higherPrincipalUnitGroup F (n + 1)).subgroupOf
        (higherPrincipalUnitGroup F n)) ≃*
    (higherPrincipalUnitGroup F n ⧸
      (higherPrincipalUnitGroup F (n + 1)).subgroupOf
        (higherPrincipalUnitGroup F n))
  exact MulEquiv.refl _

def principalUnitSuccQuotMk (n : ℕ) :
    higherPrincipalUnitGroup F n →*
      higherPrincipalUnitGroup.principalUnitSuccQuot F n := by
  change higherPrincipalUnitGroup F n →*
    (higherPrincipalUnitGroup F n ⧸
      (higherPrincipalUnitGroup F (n + 1)).subgroupOf
        (higherPrincipalUnitGroup F n))
  exact QuotientGroup.mk' ((higherPrincipalUnitGroup F (n + 1)).subgroupOf
    (higherPrincipalUnitGroup F n))

@[simp] theorem principalUnitSuccQuotConcreteEquiv_mk (n : ℕ)
    (u : higherPrincipalUnitGroup F n) :
    higherPrincipalUnitGroup.principalUnitSuccQuotConcreteEquiv F n
        (higherPrincipalUnitGroup.principalUnitSuccQuotMk F n u) =
      QuotientGroup.mk u :=
  rfl

theorem principalUnitSuccQuotMk_surjective (n : ℕ) :
    Function.Surjective (higherPrincipalUnitGroup.principalUnitSuccQuotMk F n) :=
  QuotientGroup.mk'_surjective ((higherPrincipalUnitGroup F (n + 1)).subgroupOf
    (higherPrincipalUnitGroup F n))

protected theorem principalUnitSuccQuot.inductionOn
    (n : ℕ)
    {motive : higherPrincipalUnitGroup.principalUnitSuccQuot F n → Prop}
    (q : higherPrincipalUnitGroup.principalUnitSuccQuot F n)
    (h : ∀ u : higherPrincipalUnitGroup F n,
      motive (higherPrincipalUnitGroup.principalUnitSuccQuotMk F n u)) :
    motive q := by
  change motive
    (show
      higherPrincipalUnitGroup F n ⧸
        (higherPrincipalUnitGroup F (n + 1)).subgroupOf
          (higherPrincipalUnitGroup F n) from q)
  refine QuotientGroup.induction_on q ?_
  intro u
  exact h u

def principalUnitSuccQuotLift
    {H : Type*} [Group H] (n : ℕ)
    (f : higherPrincipalUnitGroup F n →* H)
    (h : (higherPrincipalUnitGroup F (n + 1)).subgroupOf
      (higherPrincipalUnitGroup F n) ≤ f.ker) :
    higherPrincipalUnitGroup.principalUnitSuccQuot F n →* H := by
  change
    (higherPrincipalUnitGroup F n ⧸
      (higherPrincipalUnitGroup F (n + 1)).subgroupOf
        (higherPrincipalUnitGroup F n)) →* H
  exact QuotientGroup.lift
    ((higherPrincipalUnitGroup F (n + 1)).subgroupOf
      (higherPrincipalUnitGroup F n)) f h

@[simp] theorem principalUnitSuccQuotLift_mk
    {H : Type*} [Group H] (n : ℕ)
    (f : higherPrincipalUnitGroup F n →* H)
    (h : (higherPrincipalUnitGroup F (n + 1)).subgroupOf
      (higherPrincipalUnitGroup F n) ≤ f.ker)
    (u : higherPrincipalUnitGroup F n) :
    higherPrincipalUnitGroup.principalUnitSuccQuotLift F n f h
        (higherPrincipalUnitGroup.principalUnitSuccQuotMk F n u) = f u :=
  rfl

noncomputable instance principalUnitSuccQuotFinite
    [Finite F.residueField] (n : ℕ) :
    Finite (higherPrincipalUnitGroup.principalUnitSuccQuot F n) :=
  Finite.of_equiv
    (higherPrincipalUnitGroup F n ⧸
      (higherPrincipalUnitGroup F (n + 1)).subgroupOf
        (higherPrincipalUnitGroup F n))
    (higherPrincipalUnitGroup.principalUnitSuccQuotConcreteEquiv F n).symm.toEquiv

def principalUnitSuccQuotEquivGradedPiece (n : ℕ) :
    higherPrincipalUnitGroup.principalUnitSuccQuot F n ≃*
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitGradedPiece n :=
  (higherPrincipalUnitGroup.principalUnitSuccQuotConcreteEquiv F n).trans
    ((AntitoneSubgroupFiltration.principalUnitGradedPieceEquivSubquotient
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F) n).trans
      (AntitoneSubgroupFiltration.principalUnitSubquotientConcreteEquiv
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F) n (n + 1))).symm

@[simp] theorem principalUnitSuccQuotEquivGradedPiece_mk
    (n : ℕ) (u : higherPrincipalUnitGroup F n) :
    higherPrincipalUnitGroup.principalUnitSuccQuotEquivGradedPiece F n
        (higherPrincipalUnitGroup.principalUnitSuccQuotMk F n u) =
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitGradedPieceMk
        n u :=
  rfl

theorem principalUnitSuccQuotMk_eq_one_iff (n : ℕ)
    (u : higherPrincipalUnitGroup F n) :
    higherPrincipalUnitGroup.principalUnitSuccQuotMk F n u = 1 ↔
      u ∈ (higherPrincipalUnitGroup F (n + 1)).subgroupOf
        (higherPrincipalUnitGroup F n) := by
  change
    ((u : higherPrincipalUnitGroup F n ⧸
      (higherPrincipalUnitGroup F (n + 1)).subgroupOf
        (higherPrincipalUnitGroup F n)) = 1 ↔ _)
  exact QuotientGroup.eq_one_iff u

theorem principalUnitSuccQuotMk_eq_iff_div_mem (n : ℕ)
    (u v : higherPrincipalUnitGroup F n) :
    higherPrincipalUnitGroup.principalUnitSuccQuotMk F n u =
        higherPrincipalUnitGroup.principalUnitSuccQuotMk F n v ↔
      u / v ∈ (higherPrincipalUnitGroup F (n + 1)).subgroupOf
        (higherPrincipalUnitGroup F n) := by
  change
    ((u : higherPrincipalUnitGroup F n ⧸
      (higherPrincipalUnitGroup F (n + 1)).subgroupOf
        (higherPrincipalUnitGroup F n)) =
      (v : higherPrincipalUnitGroup F n ⧸
        (higherPrincipalUnitGroup F (n + 1)).subgroupOf
          (higherPrincipalUnitGroup F n)) ↔ _)
  exact QuotientGroup.eq_iff_div_mem

theorem mem_succ_subgroupOf_iff (n : ℕ)
    (u : higherPrincipalUnitGroup F n) :
    u ∈ (higherPrincipalUnitGroup F (n + 1)).subgroupOf
        (higherPrincipalUnitGroup F n) ↔
      ((u : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈
        F.maximalIdeal ^ (n + 1) := by
  rw [Subgroup.mem_subgroupOf, higherPrincipalUnitGroup.mem_iff]

theorem isUnit_one_add_of_mem_maximalIdeal_pow {n : ℕ} (hn : 1 ≤ n)
    (a : F.valuationSubring) (ha : a ∈ F.maximalIdeal ^ n) : IsUnit (1 + a) := by
  have ha1 : a ∈ F.maximalIdeal := by
    have hle : F.maximalIdeal ^ n ≤ F.maximalIdeal ^ 1 :=
      Ideal.pow_le_pow_right hn
    simpa using hle ha
  have hnon : (-a) ∈ nonunits F.valuationSubring := by
    rw [← IsLocalRing.mem_maximalIdeal]
    exact F.maximalIdeal.neg_mem ha1
  have hunit : IsUnit (1 - (-a)) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-a) hnon
  simpa [sub_neg_eq_add] using hunit

noncomputable def principalUnitOneAddOfMemPow {n : ℕ} (hn : 1 ≤ n)
    (a : F.valuationSubring) (ha : a ∈ F.maximalIdeal ^ n) : F.valuationSubringˣ :=
  (higherPrincipalUnitGroup.isUnit_one_add_of_mem_maximalIdeal_pow F hn a ha).unit

@[simp] theorem principalUnitOneAddOfMemPow_val {n : ℕ} (hn : 1 ≤ n)
    (a : F.valuationSubring) (ha : a ∈ F.maximalIdeal ^ n) :
    ((higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn a ha :
        F.valuationSubringˣ) : F.valuationSubring) =
      1 + a :=
  IsUnit.unit_spec
    (higherPrincipalUnitGroup.isUnit_one_add_of_mem_maximalIdeal_pow F hn a ha)

noncomputable def principalUnitOneAddOfMemPowSubgroup {n : ℕ} (hn : 1 ≤ n)
    (a : F.valuationSubring) (ha : a ∈ F.maximalIdeal ^ n) :
    higherPrincipalUnitGroup F n :=
  ⟨higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn a ha, by
    rw [higherPrincipalUnitGroup.mem_iff]
    simp [higherPrincipalUnitGroup.principalUnitOneAddOfMemPow_val, ha]
  ⟩

@[simp] theorem principalUnitOneAddOfMemPowSubgroup_val {n : ℕ} (hn : 1 ≤ n)
    (a : F.valuationSubring) (ha : a ∈ F.maximalIdeal ^ n) :
    ((higherPrincipalUnitGroup.principalUnitOneAddOfMemPowSubgroup F hn a ha :
        higherPrincipalUnitGroup F n) : F.valuationSubringˣ) =
      higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn a ha :=
  rfl

noncomputable def principalUnitSuccQuotOfIdealPow (n : ℕ) (hn : 1 ≤ n) :
    ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) →
      higherPrincipalUnitGroup.principalUnitSuccQuot F n :=
  fun a =>
    higherPrincipalUnitGroup.principalUnitSuccQuotMk F n
      (higherPrincipalUnitGroup.principalUnitOneAddOfMemPowSubgroup F hn a.1 a.2)

@[simp] theorem principalUnitSuccQuotOfIdealPow_apply (n : ℕ) (hn : 1 ≤ n)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn a =
      higherPrincipalUnitGroup.principalUnitSuccQuotMk F n
        (higherPrincipalUnitGroup.principalUnitOneAddOfMemPowSubgroup F hn a.1 a.2) :=
  rfl

theorem principalUnitSuccQuotOfIdealPow_eq_one_of_mem_succ
    (n : ℕ) (hn : 1 ≤ n)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u))
    (ha : (a : F.valuationSubring) ∈ F.maximalIdeal ^ (n + 1)) :
    higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn a = 1 := by
  apply (higherPrincipalUnitGroup.principalUnitSuccQuotMk_eq_one_iff F n _).2
  rw [higherPrincipalUnitGroup.mem_succ_subgroupOf_iff]
  simp [higherPrincipalUnitGroup.principalUnitOneAddOfMemPowSubgroup,
    higherPrincipalUnitGroup.principalUnitOneAddOfMemPow_val, ha]

theorem principalUnitSuccQuotOfIdealPow_eq_of_sub_mem_succ
    (n : ℕ) (hn : 1 ≤ n)
    (a b : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u))
    (hab : ((a : F.valuationSubring) - (b : F.valuationSubring)) ∈
      F.maximalIdeal ^ (n + 1)) :
    higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn a =
      higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn b := by
  apply (higherPrincipalUnitGroup.principalUnitSuccQuotMk_eq_iff_div_mem F n _ _).2
  rw [higherPrincipalUnitGroup.mem_succ_subgroupOf_iff]
  change (((higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            (a : F.valuationSubring) a.2 /
          higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            (b : F.valuationSubring) b.2 : F.valuationSubringˣ) :
        F.valuationSubring) - 1) ∈ F.maximalIdeal ^ (n + 1)
  rw [show (((higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            (a : F.valuationSubring) a.2 /
          higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            (b : F.valuationSubring) b.2 : F.valuationSubringˣ) :
        F.valuationSubring) - 1) =
      ((a : F.valuationSubring) - (b : F.valuationSubring)) *
        ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
          (b : F.valuationSubring) b.2)⁻¹ by
    simp only [div_eq_mul_inv, Units.val_mul]
    rw [higherPrincipalUnitGroup.principalUnitOneAddOfMemPow_val F hn
      (a : F.valuationSubring) a.2]
    have hbval :
        ((higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            (b : F.valuationSubring) b.2 : F.valuationSubringˣ) :
          F.valuationSubring) = 1 + (b : F.valuationSubring) :=
      higherPrincipalUnitGroup.principalUnitOneAddOfMemPow_val F hn
        (b : F.valuationSubring) b.2
    have hbinv :
        ((higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            (b : F.valuationSubring) b.2 : F.valuationSubringˣ) :
          F.valuationSubring) *
          ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            (b : F.valuationSubring) b.2)⁻¹ = 1 := by
      simp
    calc
      (1 + (a : F.valuationSubring)) *
            ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
              (b : F.valuationSubring) b.2)⁻¹ - 1 =
          (1 + (a : F.valuationSubring)) *
              ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
                (b : F.valuationSubring) b.2)⁻¹ -
            ((higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
                (b : F.valuationSubring) b.2 : F.valuationSubringˣ) :
              F.valuationSubring) *
              ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
                (b : F.valuationSubring) b.2)⁻¹ := by
        rw [hbinv]
      _ = ((a : F.valuationSubring) - (b : F.valuationSubring)) *
            ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
              (b : F.valuationSubring) b.2)⁻¹ := by
        rw [hbval]
        ring]
  exact (F.maximalIdeal ^ (n + 1)).mul_mem_right _ hab

theorem principalUnitSuccQuotOfIdealPow_eq_one_iff
    (n : ℕ) (hn : 1 ≤ n)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn a = 1 ↔
      (a : F.valuationSubring) ∈ F.maximalIdeal ^ (n + 1) := by
  constructor
  · intro h
    have hmem :=
      (higherPrincipalUnitGroup.principalUnitSuccQuotMk_eq_one_iff F n _).1 h
    rw [higherPrincipalUnitGroup.mem_succ_subgroupOf_iff] at hmem
    simpa [higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow,
      higherPrincipalUnitGroup.principalUnitOneAddOfMemPowSubgroup,
      higherPrincipalUnitGroup.principalUnitOneAddOfMemPow_val] using hmem
  · intro ha
    exact higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow_eq_one_of_mem_succ
      F n hn a ha

theorem maximalIdealPow_mul_mem_succ {n : ℕ} (hn : 1 ≤ n)
    (a b : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    ((a : F.valuationSubring) * (b : F.valuationSubring)) ∈
      F.maximalIdeal ^ (n + 1) := by
  have hmul :
      ((a : F.valuationSubring) * (b : F.valuationSubring)) ∈
        F.maximalIdeal ^ (n + n) := by
    simpa [pow_add] using (Ideal.mul_mem_mul a.2 b.2)
  have hle : F.maximalIdeal ^ (n + n) ≤ F.maximalIdeal ^ (n + 1) :=
    Ideal.pow_le_pow_right (Nat.add_le_add_left hn n)
  exact hle hmul

theorem principalUnitSuccQuotOfIdealPow_add
    (n : ℕ) (hn : 1 ≤ n)
    (a b : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn (a + b) =
      higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn a *
        higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn b := by
  rw [higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow_apply,
    higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow_apply,
    higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow_apply,
    ← map_mul]
  symm
  apply (higherPrincipalUnitGroup.principalUnitSuccQuotMk_eq_iff_div_mem F n _ _).2
  rw [higherPrincipalUnitGroup.mem_succ_subgroupOf_iff]
  change ((((higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
              (a : F.valuationSubring) a.2 *
            higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
              (b : F.valuationSubring) b.2 : F.valuationSubringˣ) /
          higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
              F.valuationSubring) (a + b).2 : F.valuationSubringˣ) :
        F.valuationSubring) - 1) ∈ F.maximalIdeal ^ (n + 1)
  rw [show ((((higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
              (a : F.valuationSubring) a.2 *
            higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
              (b : F.valuationSubring) b.2 : F.valuationSubringˣ) /
          higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
              F.valuationSubring) (a + b).2 : F.valuationSubringˣ) :
        F.valuationSubring) - 1) =
      ((a : F.valuationSubring) * (b : F.valuationSubring)) *
        ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
          ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
            F.valuationSubring) (a + b).2)⁻¹ by
    simp only [div_eq_mul_inv, Units.val_mul]
    rw [higherPrincipalUnitGroup.principalUnitOneAddOfMemPow_val F hn
      (a : F.valuationSubring) a.2,
      higherPrincipalUnitGroup.principalUnitOneAddOfMemPow_val F hn
        (b : F.valuationSubring) b.2]
    have habval :
        ((higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
              F.valuationSubring) (a + b).2 : F.valuationSubringˣ) :
          F.valuationSubring) =
          1 + (a : F.valuationSubring) + (b : F.valuationSubring) := by
      rw [higherPrincipalUnitGroup.principalUnitOneAddOfMemPow_val F hn
        ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
          F.valuationSubring) (a + b).2]
      change 1 + ((a : F.valuationSubring) + (b : F.valuationSubring)) =
        1 + (a : F.valuationSubring) + (b : F.valuationSubring)
      ring
    have habinv :
        ((higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
              F.valuationSubring) (a + b).2 : F.valuationSubringˣ) :
          F.valuationSubring) *
          ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
            ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
              F.valuationSubring) (a + b).2)⁻¹ = 1 := by
      simp
    calc
      ((1 + (a : F.valuationSubring)) * (1 + (b : F.valuationSubring))) *
            ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
              ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
                F.valuationSubring) (a + b).2)⁻¹ - 1 =
          ((1 + (a : F.valuationSubring)) * (1 + (b : F.valuationSubring))) *
              ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
                ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
                  F.valuationSubring) (a + b).2)⁻¹ -
            ((higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
                ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
                  F.valuationSubring) (a + b).2 : F.valuationSubringˣ) :
              F.valuationSubring) *
              ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
                ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
                  F.valuationSubring) (a + b).2)⁻¹ := by
        rw [habinv]
      _ = ((a : F.valuationSubring) * (b : F.valuationSubring)) *
            ↑(higherPrincipalUnitGroup.principalUnitOneAddOfMemPow F hn
              ((a + b : (F.maximalIdeal ^ n : Ideal F.valuationSubring)) :
                F.valuationSubring) (a + b).2)⁻¹ := by
        rw [habval]
        ring]
  exact (F.maximalIdeal ^ (n + 1)).mul_mem_right _
    (higherPrincipalUnitGroup.maximalIdealPow_mul_mem_succ F hn a b)

noncomputable def principalUnitSuccQuotOfMaximalIdealPowSuccQuot
    (n : ℕ) (hn : 1 ≤ n) :
    ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot F.toDVF n →
      higherPrincipalUnitGroup.principalUnitSuccQuot F n :=
  ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotLift
    F.toDVF n
    (higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn)
    (fun a b hsub =>
      higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow_eq_of_sub_mem_succ
        F n hn a b (by simpa using hsub))

@[simp] theorem principalUnitSuccQuotOfMaximalIdealPowSuccQuot_mk
    (n : ℕ) (hn : 1 ≤ n)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
        (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n a) =
      higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn a :=
  rfl

@[simp] theorem principalUnitSuccQuotOfMaximalIdealPowSuccQuot_map_zero
    (n : ℕ) (hn : 1 ≤ n) :
    higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn 0 = 1 := by
  rw [← map_zero
    (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n)]
  change higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
      (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n
        (0 : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u))) = 1
  rw [higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot_mk]
  exact higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow_eq_one_of_mem_succ
    F n hn (0 : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) (by simp)

theorem principalUnitSuccQuotOfMaximalIdealPowSuccQuot_map_add
    (n : ℕ) (hn : 1 ≤ n)
    (x y : ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot F.toDVF n) :
    higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn (x + y) =
      higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn x *
        higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn y := by
  refine
    ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot.inductionOn₂
      (motive := fun x' y' =>
        higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot
            F n hn (x' + y') =
          higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot
              F n hn x' *
            higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot
              F n hn y')
      F.toDVF n x y ?_
  intro a b
  let qa :
      ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot F.toDVF n :=
    ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n a
  let qb :
      ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot F.toDVF n :=
    ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n b
  have hleft :
      higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
          (qa + qb) =
        higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
          (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk
            F.toDVF n (a + b)) := by
    have hadd : qa + qb =
        ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk
          F.toDVF n (a + b) := by
      exact (map_add
        (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk
          F.toDVF n) a b).symm
    exact congrArg
      (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn) hadd
  have hrep :
      higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
          (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk
            F.toDVF n (a + b)) =
        higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn qa *
          higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn qb := by
    dsimp [qa, qb]
    change higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
        (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n (a + b)) =
      higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
        (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n a) *
      higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
        (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n b)
    rw [higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot_mk,
      higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot_mk,
      higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot_mk]
    exact higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow_add F n hn a b
  exact hleft.trans hrep

noncomputable def principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd
    (n : ℕ) (hn : 1 ≤ n) :
    ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot F.toDVF n →+
      Additive (higherPrincipalUnitGroup.principalUnitSuccQuot F n) where
  toFun x := Additive.ofMul
    (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn x)
  map_zero' := by
    change Additive.ofMul
        (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn 0) = 0
    simp
  map_add' x y := by
    change Additive.ofMul
        (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn (x + y)) =
      Additive.ofMul
        (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn x *
          higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn y)
    rw [higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot_map_add]

@[simp] theorem principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd_apply
    (n : ℕ) (hn : 1 ≤ n) (x : ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot F.toDVF n) :
    higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd F n hn x =
      Additive.ofMul
        (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn x) :=
  rfl

theorem principalUnitSuccQuotOfMaximalIdealPowSuccQuot_eq_one_iff
    (n : ℕ) (hn : 1 ≤ n) (x : ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot F.toDVF n) :
    higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn x = 1 ↔
      x = 0 := by
  refine
    ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot.inductionOn
      (motive := fun x' =>
        higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot
            F n hn x' = 1 ↔ x' = 0)
      F.toDVF n x ?_
  intro a
  rw [← map_zero
    (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n)]
  change higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
      (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n a) = 1 ↔
    (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n a :
      ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot F.toDVF n) = 0
  rw [higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot_mk,
    ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk_eq_zero_iff]
  exact higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow_eq_one_iff F n hn a

theorem principalUnitSuccQuotOfMaximalIdealPowSuccQuot_surjective
    (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective
      (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn) := by
  intro x
  rcases higherPrincipalUnitGroup.principalUnitSuccQuotMk_surjective F n x with ⟨u, rfl⟩
  let a0 : F.valuationSubring := ((u : F.valuationSubringˣ) : F.valuationSubring) - 1
  have ha0 : a0 ∈ F.maximalIdeal ^ n := by
    dsimp [a0]
    exact (higherPrincipalUnitGroup.mem_iff F n (u : F.valuationSubringˣ)).1 u.2
  let a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) := ⟨a0, ha0⟩
  refine ⟨ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n a, ?_⟩
  rw [higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot_mk,
    higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow_apply]
  congr 1
  dsimp [a]
  apply Subtype.ext
  rw [higherPrincipalUnitGroup.principalUnitOneAddOfMemPowSubgroup_val]
  apply Units.ext
  rw [higherPrincipalUnitGroup.principalUnitOneAddOfMemPow_val]
  dsimp [a0]
  ring

theorem principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd_surjective
    (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective
      (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd F n hn) := by
  intro y
  rcases higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot_surjective
      F n hn (Additive.toMul y) with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  change Additive.ofMul
      (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn x) = y
  rw [hx]
  rfl

theorem principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd_injective
    (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective
      (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd F n hn) := by
  intro x y hxy
  have hzero :
      higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd F n hn
        (x - y) = 0 := by
    rw [map_sub, hxy]
    exact sub_self
      (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd
        F n hn y)
  have hmul :
      higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
        (x - y) = 1 := by
    change Additive.ofMul
        (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
          (x - y)) =
      Additive.ofMul (1 : higherPrincipalUnitGroup.principalUnitSuccQuot F n) at hzero
    exact Additive.ofMul.injective hzero
  have hxmy : x - y = 0 :=
    (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot_eq_one_iff
      F n hn (x - y)).1 hmul
  exact sub_eq_zero.mp hxmy

noncomputable def maximalIdealPowSuccQuotAddEquivPrincipalUnitSuccQuot
    (n : ℕ) (hn : 1 ≤ n) :
    ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot F.toDVF n ≃+
      Additive (higherPrincipalUnitGroup.principalUnitSuccQuot F n) :=
  AddEquiv.ofBijective
    (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd F n hn)
    ⟨higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd_injective
        F n hn,
      higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd_surjective
        F n hn⟩

@[simp] theorem maximalIdealPowSuccQuotAddEquivPrincipalUnitSuccQuot_apply
    (n : ℕ) (hn : 1 ≤ n) (x : ValuationTheory.DiscreteValuationField.DVF.MaximalIdealPowSuccQuot F.toDVF n) :
    higherPrincipalUnitGroup.maximalIdealPowSuccQuotAddEquivPrincipalUnitSuccQuot
        F n hn x =
      higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd F n hn x :=
  rfl

noncomputable def principalUnitSuccQuotAddEquivResidueOfUniformizer
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) (hn : 1 ≤ n) :
    Additive (higherPrincipalUnitGroup.principalUnitSuccQuot F n) ≃+ F.residueField :=
  (higherPrincipalUnitGroup.maximalIdealPowSuccQuotAddEquivPrincipalUnitSuccQuot
      F n hn).symm.trans
    (ValuationTheory.DiscreteValuationField.DVF.residueAddEquivMaximalIdealPowSuccQuotOfUniformizer F.toDVF hpi n).symm

theorem card_principalUnitSuccQuot_eq_residue_of_uniformizer
    [Finite F.residueField]
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (higherPrincipalUnitGroup.principalUnitSuccQuot F n) =
      Nat.card F.residueField := by
  calc
    Nat.card (higherPrincipalUnitGroup.principalUnitSuccQuot F n) =
        Nat.card (Additive
          (higherPrincipalUnitGroup.principalUnitSuccQuot F n)) :=
      Nat.card_congr
        (Additive.ofMul :
          higherPrincipalUnitGroup.principalUnitSuccQuot F n ≃
            Additive (higherPrincipalUnitGroup.principalUnitSuccQuot F n))
    _ = Nat.card F.residueField :=
      Nat.card_congr
        (higherPrincipalUnitGroup.principalUnitSuccQuotAddEquivResidueOfUniformizer
          F hpi n hn).toEquiv

theorem card_principalUnitSubquotient_one_eq_residue_pow_of_uniformizer
    [Finite F.residueField]
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (higherPrincipalUnitGroup F 1 ⧸
        (higherPrincipalUnitGroup F n).subgroupOf
          (higherPrincipalUnitGroup F 1)) =
      Nat.card F.residueField ^ (n - 1) := by
  let U := higherPrincipalUnitGroup.toPrincipalUnitFiltration F
  let hfinite (i j : ℕ) : Finite (U.principalUnitSubquotient i j) := by
    exact
      higherPrincipalUnitGroup.finite_principalUnitSubquotient_of_finite_residue
        F i j
  have hN : ∀ i : ℕ, (U.principalUnitSubgroup i).Normal := by
    intro i
    change (higherPrincipalUnitGroup F i).Normal
    infer_instance
  have hn_eq : 1 + (n - 1) = n :=
    by
      simpa [Nat.succ_eq_add_one, Nat.add_comm] using
        (Nat.succ_pred_eq_of_pos hn)
  calc
    Nat.card (U.principalUnitSubquotient 1 n) =
        Nat.card (U.principalUnitSubquotient 1 (1 + (n - 1))) := by
          rw [hn_eq]
    _ =
        ∏ i ∈ Finset.range (n - 1),
          Nat.card (U.principalUnitGradedPiece (1 + i)) := by
          rw [U.card_principalUnitSubquotient_eq_prod_gradedPiece hN 1 (n - 1)]
    _ =
        ∏ _i ∈ Finset.range (n - 1), Nat.card F.residueField := by
          apply Finset.prod_congr rfl
          intro i _hi
          have hpos : 1 ≤ 1 + i := by omega
          calc
            Nat.card (U.principalUnitGradedPiece (1 + i)) =
                Nat.card
                  (higherPrincipalUnitGroup.principalUnitSuccQuot F (1 + i)) :=
              Nat.card_congr
                (higherPrincipalUnitGroup.principalUnitSuccQuotEquivGradedPiece
                  F (1 + i)).symm.toEquiv
            _ = Nat.card F.residueField :=
              higherPrincipalUnitGroup.card_principalUnitSuccQuot_eq_residue_of_uniformizer
                F hpi (1 + i) hpos
    _ = Nat.card F.residueField ^ (n - 1) := by
          simp

@[simp] theorem principalUnitSuccQuotAddEquivResidueOfUniformizer_symm_residue
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) (hn : 1 ≤ n) (r : F.valuationSubring) :
    (higherPrincipalUnitGroup.principalUnitSuccQuotAddEquivResidueOfUniformizer
        F hpi n hn).symm (F.residueMap r) =
      Additive.ofMul
        (higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn
          (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowMulUniformizerPowMap F.toDVF hpi n r)) := by
  rw [higherPrincipalUnitGroup.principalUnitSuccQuotAddEquivResidueOfUniformizer]
  rw [AddEquiv.symm_trans_apply]
  simp only [AddEquiv.symm_symm]
  rw [ValuationTheory.DiscreteValuationField.DVF.residueAddEquivMaximalIdealPowSuccQuotOfUniformizer_residue]
  rw [higherPrincipalUnitGroup.maximalIdealPowSuccQuotAddEquivPrincipalUnitSuccQuot_apply]
  rw [higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuotAdd_apply]
  change Additive.ofMul
      (higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot F n hn
        (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowSuccQuotMk F.toDVF n
          (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowMulUniformizerPowMap F.toDVF hpi n r))) =
    Additive.ofMul
      (higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn
        (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowMulUniformizerPowMap F.toDVF hpi n r))
  rw [higherPrincipalUnitGroup.principalUnitSuccQuotOfMaximalIdealPowSuccQuot_mk]

@[simp] theorem principalUnitSuccQuotAddEquivResidueOfUniformizer_coord
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) (hn : 1 ≤ n) (r : F.valuationSubring) :
    higherPrincipalUnitGroup.principalUnitSuccQuotAddEquivResidueOfUniformizer
        F hpi n hn
        (Additive.ofMul
          (higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn
            (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowMulUniformizerPowMap F.toDVF hpi n r))) =
      F.residueMap r := by
  let E := higherPrincipalUnitGroup.principalUnitSuccQuotAddEquivResidueOfUniformizer
    F hpi n hn
  have hcoord :
      E.symm (F.residueMap r) =
        Additive.ofMul
          (higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn
            (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowMulUniformizerPowMap F.toDVF hpi n r)) := by
    simp [E]
  change E
      (Additive.ofMul
        (higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow F n hn
          (ValuationTheory.DiscreteValuationField.DVF.maximalIdealPowMulUniformizerPowMap F.toDVF hpi n r))) =
    F.residueMap r
  rw [← hcoord]
  exact E.apply_symm_apply (F.residueMap r)

theorem unitsModPrincipalUnitEquivOfPreserves_mem_principalUnitClassInQuotient_iff
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    {m n : ℕ} (hmn : m ≤ n)
    (q : F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n) :
    unitsModPrincipalUnitEquivOfPreserves F e hmem n q ∈
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient
          m n ↔
      q ∈
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient
          m n := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
    (higherPrincipalUnitGroup F n) q
  have hleft' :
      QuotientGroup.mk' (higherPrincipalUnitGroup F n)
          (valuationSubringUnitEquivOfPreserves F e hmem u) ∈
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient
          m n ↔
      valuationSubringUnitEquivOfPreserves F e hmem u ∈
        higherPrincipalUnitGroup F m := by
    exact
      AntitoneSubgroupFiltration.quotient_principalUnitSubgroup_mk_mem_classInQuotient_iff
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F) hmn
          (valuationSubringUnitEquivOfPreserves F e hmem u)
  have hright' :
      QuotientGroup.mk' (higherPrincipalUnitGroup F n) u ∈
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient
          m n ↔
      u ∈ higherPrincipalUnitGroup F m := by
    exact
      AntitoneSubgroupFiltration.quotient_principalUnitSubgroup_mk_mem_classInQuotient_iff
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F) hmn u
  rw [unitsModPrincipalUnitEquivOfPreserves_mk]
  rw [hleft', hright']
  exact valuationSubringUnitEquivOfPreserves_mem_principalUnit_iff F e hmem m u

theorem unitsModPrincipalUnitEquivOfPreserves_div_mem_principalUnitClass_one
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (hres :
      ∀ x : F.residueField,
        valuationSubringResidueFieldEquivOfPreserves F e hmem x = x)
    (n : ℕ)
    (q : F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F n) :
    unitsModPrincipalUnitEquivOfPreserves F e hmem n q / q ∈
      (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient
        1 n := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
    (higherPrincipalUnitGroup F n) q
  have hdisp :
      valuationSubringUnitEquivOfPreserves F e hmem u / u ∈
        higherPrincipalUnitGroup F 1 :=
    unitEquiv_div_mem_principalUnit_one_of_residueFieldEquiv_fixed
      F e hmem hres u
  have hclass' :
      QuotientGroup.mk' (higherPrincipalUnitGroup F n)
          (valuationSubringUnitEquivOfPreserves F e hmem u / u) ∈
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient
          1 n := by
    apply
      AntitoneSubgroupFiltration.principalUnitSubgroupClassInQuotient_mk_mem
        (higherPrincipalUnitGroup.toPrincipalUnitFiltration F)
    exact hdisp
  rw [unitsModPrincipalUnitEquivOfPreserves_mk]
  simpa only [map_div] using hclass'

theorem finite_principalUnitSubgroupClassInQuotient_of_finite_residue
    [Finite F.residueField] (i : ℕ) :
    Finite
      ((higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroupClassInQuotient
        i (i + 1)) := by
  have :
      Finite
        (F.valuationSubringˣ ⧸
          (higherPrincipalUnitGroup.toPrincipalUnitFiltration F).principalUnitSubgroup
            (i + 1)) := by
    change Finite
      (F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F (i + 1))
    exact
      higherPrincipalUnitGroup.finite_unitsModHigherPrincipalUnitGroup_of_finite_residue
        F (i + 1)
  exact Finite.of_injective Subtype.val Subtype.val_injective

end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory
end


-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCoreBase.PowerSeriesComposition
section
noncomputable section

local instance {A : Type*} [AddCommMonoid A] [IsAddTorsionFree A] : HasUniqueDiv A :=
  ⟨fun _ hn _ _ h => eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) h⟩

noncomputable local instance instancePowerSeriesComposition1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


namespace PowerSeries

theorem alternating_mul_one_add_X
    (A : Type*) [CommRing A] :
    (PowerSeries.mk fun n : ℕ => (-1 : A) ^ n) *
        (1 + PowerSeries.X : PowerSeries A) = 1 := by
  have h :=
    congrArg (PowerSeries.evalNegHom (A := A))
      (PowerSeries.mk_one_mul_one_sub_eq_one A)
  have hmk' :
      PowerSeries.evalNegHom (PowerSeries.mk (1 : ℕ → A)) =
        PowerSeries.mk fun n : ℕ => (-1 : A) ^ n := by
    ext n
    simp [PowerSeries.evalNegHom, PowerSeries.rescale_mk]
  simpa [hmk', sub_eq_add_neg] using h

theorem eq_zero_of_derivative_mul_one_add_X_eq_self
    (A : Type*) [CommRing A] [IsAddTorsionFree A] {f : PowerSeries A}
    (hD :
      PowerSeries.derivative f * (1 + PowerSeries.X : PowerSeries A) = f)
    (hc : PowerSeries.constantCoeff f = 0) :
    f = 0 := by
  ext n
  induction n with
  | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hc]
      simp
  | succ n ih =>
      cases n with
      | zero =>
          have hcoeff := congrArg (PowerSeries.coeff 0) hD
          have hmul :
              PowerSeries.derivative f *
                  (1 + PowerSeries.X : PowerSeries A) =
                PowerSeries.derivative f +
                  PowerSeries.derivative f * PowerSeries.X := by
            ring
          rw [hmul, map_add, PowerSeries.coeff_zero_mul_X, add_zero, PowerSeries.coeff_zero_eq_constantCoeff, hc] at hcoeff
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
            PowerSeries.coeff_derivative] at hcoeff
          simpa using hcoeff
      | succ n =>
          have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hD
          have hmul :
              PowerSeries.derivative f *
                  (1 + PowerSeries.X : PowerSeries A) =
                PowerSeries.derivative f +
                  PowerSeries.derivative f * PowerSeries.X := by
            ring
          rw [hmul, map_add, PowerSeries.coeff_succ_mul_X,
            PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hcoeff
          simp [ih] at hcoeff
          have hzero :
              PowerSeries.coeff (n + 2) f *
                  ((Nat.succ (n + 1) : ℕ) : A) = 0 := by
            simpa using hcoeff
          rw [mul_comm, ← nsmul_eq_mul] at hzero
          simpa using
            (smul_right_inj (Nat.succ_ne_zero (n + 1))).mp
              (by simpa using hzero)

theorem eq_one_add_X_of_derivative_mul_one_add_X_eq_self
    (A : Type*) [CommRing A] [IsAddTorsionFree A] {f : PowerSeries A}
    (hD :
      PowerSeries.derivative f * (1 + PowerSeries.X : PowerSeries A) = f)
    (hc : PowerSeries.constantCoeff f = 1) :
    f = 1 + PowerSeries.X := by
  have hbase :
      PowerSeries.derivative (1 + PowerSeries.X : PowerSeries A) *
          (1 + PowerSeries.X : PowerSeries A) =
        (1 + PowerSeries.X : PowerSeries A) := by
    simp
  have hzero :
      PowerSeries.derivative (f - (1 + PowerSeries.X : PowerSeries A)) *
          (1 + PowerSeries.X : PowerSeries A) =
        f - (1 + PowerSeries.X : PowerSeries A) := by
    rw [map_sub, sub_mul, hD, hbase]
  have hczero :
      PowerSeries.constantCoeff
          (f - (1 + PowerSeries.X : PowerSeries A)) = 0 := by
    simp [hc]
  have h := eq_zero_of_derivative_mul_one_add_X_eq_self
    A hzero hczero
  exact sub_eq_zero.mp h

theorem eq_X_of_derivative_eq_one
    (A : Type*) [CommRing A] [IsAddTorsionFree A] {f : PowerSeries A}
    (hD : PowerSeries.derivative f = 1)
    (hc : PowerSeries.constantCoeff f = 0) :
    f = PowerSeries.X := by
  apply PowerSeries.derivative.ext
  · rw [hD, PowerSeries.derivative_X]
  · simp [hc]

theorem exp_subst_log_eq_one_add_X
    (A : Type*) [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A] :
    PowerSeries.subst (PowerSeries.log A) (PowerSeries.exp A) =
      (1 + PowerSeries.X : PowerSeries A) := by
  let l : PowerSeries A := PowerSeries.log A
  have hl0 : PowerSeries.constantCoeff l = 0 :=
    PowerSeries.constantCoeff_log
  have hl : PowerSeries.HasSubst l := by
    simpa [l] using PowerSeries.HasSubst.log (A := A)
  let f : PowerSeries A := PowerSeries.subst l (PowerSeries.exp A)
  have hD :
      PowerSeries.derivative f * (1 + PowerSeries.X : PowerSeries A) = f := by
    dsimp [f]
    rw [PowerSeries.derivative_subst hl]
    rw [PowerSeries.derivative_exp]
    calc
      (PowerSeries.subst l (PowerSeries.exp A) *
            PowerSeries.derivative l) *
          (1 + PowerSeries.X : PowerSeries A) =
        PowerSeries.subst l (PowerSeries.exp A) *
          (PowerSeries.derivative l *
            (1 + PowerSeries.X : PowerSeries A)) := by
          ring
      _ = PowerSeries.subst l (PowerSeries.exp A) * 1 := by
          rw [show
            PowerSeries.derivative l *
              (1 + PowerSeries.X : PowerSeries A) = 1 by
              simpa [l] using
                PowerSeries.derivative_log_mul_one_add_X (A := A)]
      _ = PowerSeries.subst l (PowerSeries.exp A) := by
          rw [mul_one]
  have hc : PowerSeries.constantCoeff f = 1 := by
    dsimp [f]
    change MvPowerSeries.constantCoeff
      (PowerSeries.subst l (PowerSeries.exp A)) = 1
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hl0]
    exact PowerSeries.constantCoeff_exp
  exact
    eq_one_add_X_of_derivative_mul_one_add_X_eq_self
      A hD hc

theorem log_subst_exp_sub_one_eq_X
    (A : Type*) [CommRing A] [Algebra ℚ A] [IsAddTorsionFree A] :
    PowerSeries.subst ((PowerSeries.exp A) - 1) (PowerSeries.log A) =
      (PowerSeries.X : PowerSeries A) := by
  let e : PowerSeries A := PowerSeries.exp A - 1
  have he0 : PowerSeries.constantCoeff e = 0 := by
    simp [e]
  have he : PowerSeries.HasSubst e :=
    PowerSeries.HasSubst.of_constantCoeff_zero' he0
  let l : PowerSeries A := PowerSeries.log A
  let f : PowerSeries A := PowerSeries.subst e l
  have hde : PowerSeries.derivative e = PowerSeries.exp A := by
    simp [e, PowerSeries.derivative_exp]
  have hsubst_deriv_mul_exp :
      PowerSeries.subst e (PowerSeries.derivative l) *
          PowerSeries.exp A = 1 := by
    have hlog :
        PowerSeries.derivative l *
            (1 + PowerSeries.X : PowerSeries A) = 1 := by
      simpa [l] using
        PowerSeries.derivative_log_mul_one_add_X (A := A)
    have hsubst :=
      congrArg (fun q : PowerSeries A => PowerSeries.subst e q) hlog
    have hone : PowerSeries.subst e (1 : PowerSeries A) = 1 := by
      rw [← PowerSeries.coe_substAlgHom he]
      simp
    change PowerSeries.subst e
        (PowerSeries.derivative l * (1 + PowerSeries.X : PowerSeries A)) =
      PowerSeries.subst e (1 : PowerSeries A) at hsubst
    rw [PowerSeries.subst_mul he, PowerSeries.subst_add he,
      PowerSeries.subst_X he, hone] at hsubst
    have hone_add_e : (1 : PowerSeries A) + e = PowerSeries.exp A := by
      dsimp [e]
      ring
    simpa [hone_add_e] using hsubst
  have hD : PowerSeries.derivative f = 1 := by
    dsimp [f]
    calc
      PowerSeries.derivative (PowerSeries.subst e l) =
          PowerSeries.subst e (PowerSeries.derivative l) *
            PowerSeries.derivative e := by
        rw [PowerSeries.derivative_subst he]
      _ = PowerSeries.subst e (PowerSeries.derivative l) *
            PowerSeries.exp A := by
        rw [hde]
      _ = 1 := hsubst_deriv_mul_exp
  have hc : PowerSeries.constantCoeff f = 0 := by
    dsimp [f]
    change MvPowerSeries.constantCoeff (PowerSeries.subst e l) = 0
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero he0]
    exact PowerSeries.constantCoeff_log
  exact eq_X_of_derivative_eq_one A hD hc

end PowerSeries

end
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormContinuity
section
noncomputable section

universe u v

namespace LocalFieldTheory

open scoped ValuativeRel
open LocalFieldTheory.IsNonarchimedeanLocalField

theorem algebraNorm_continuous_of_finiteDimensional
    (K : Type u) (L : Type v)
    [NontriviallyNormedField K] [NormedField L]
    [Algebra K L] [FiniteDimensional K L] [CompleteSpace K]
    [ContinuousSMul K L] :
    Continuous (Algebra.norm K : L → K) := by
  classical
  let b := Module.Free.chooseBasis K L
  rw [show (Algebra.norm K : L → K) =
      fun x => (Algebra.leftMulMatrix b x).det by
    funext x
    exact Algebra.norm_eq_matrix_det b x]
  apply Continuous.matrix_det
  exact (Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional

theorem normUnits_continuous_of_finiteDimensional
    (K : Type u) (L : Type v)
    [NontriviallyNormedField K] [NormedField L]
    [Algebra K L] [FiniteDimensional K L] [CompleteSpace K]
    [ContinuousSMul K L] :
    Continuous (normUnits K L) := by
  unfold normUnits
  exact Continuous.units_map (Algebra.norm K : L →* K)
    (algebraNorm_continuous_of_finiteDimensional K L)

theorem integerUnitsToFieldUnits_continuous
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] :
    Continuous (integerUnitsToFieldUnits K) := by
  unfold IsNonarchimedeanLocalField.integerUnitsToFieldUnits
  exact Continuous.units_map
    ((algebraMap 𝒪[K] K).toMonoidHom) continuous_subtype_val

end LocalFieldTheory
end
end

