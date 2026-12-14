import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book034AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book035LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book036LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book037LocalClassFieldTheory

-- ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainMultiplicativity.CorrectionSum
section
universe u

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory
open scoped BigOperators

def frobeniusMultiplicativityCorrectionTerm
    {R : IntegralRepGroupType} [Group R]
    (B : Rep ℤ R) (τ₁ : R) (p₁ p₃ p₄ : B.V) : Fin 3 → B.V :=
  ![p₄ - p₃, p₁ - p₃, p₃ - B.ρ τ₁ p₃]

def frobeniusMultiplicativityCorrectionAction {R : Type*} [Group R]
    (τ₁ τ₄ : R) : Fin 3 → R :=
  ![τ₄, τ₁, τ₄]

section correctionActionDegrees

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

theorem frobeniusMultiplicativityCorrectionAction_mem_degreeKernel
    (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ₁ σ₂ : D.FrobeniusElements K L hLK)
    (hφ : D.frobeniusExponent K L hLK φ = 1) :
    let σ₄ := D.frobeniusActionConjugate K L hLK φ σ₂
      (D.frobeniusExponent K L hLK σ₁)
    let τ₁ := D.frobeniusActionRemainder K L hLK φ σ₁
    let τ₄ := D.frobeniusActionRemainder K L hLK φ σ₄
    ∀ i : Fin 3,
      frobeniusMultiplicativityCorrectionAction τ₁ τ₄ i ∈
        (D.extensionNormalizedDegreeContinuous K L hLK).toMonoidHom.ker := by
  dsimp only
  let σ₄ := D.frobeniusActionConjugate K L hLK φ σ₂
    (D.frobeniusExponent K L hLK σ₁)
  let τ₁ := D.frobeniusActionRemainder K L hLK φ σ₁
  let τ₄ := D.frobeniusActionRemainder K L hLK φ σ₄
  have hτ₁ := D.frobeniusActionRemainder_mem_degreeKernel
    K L hLK φ σ₁ hφ
  have hτ₄ := D.frobeniusActionRemainder_mem_degreeKernel
    K L hLK φ σ₄ hφ
  intro i
  fin_cases i
  · exact hτ₄
  · exact hτ₁
  · exact hτ₄

end DegreeData

end correctionActionDegrees

theorem frobeniusMultiplicativity_actionDifference_eq_correctionSum
    {R : IntegralRepGroupType} [Group R] (B : Rep ℤ R)
    (τ₁ τ₄ : R) (p₁ p₃ p₄ : B.V) :
    (B.ρ τ₄ p₄ - p₄) + (B.ρ τ₁ p₁ - p₁) +
        (p₃ - B.ρ (τ₄ * τ₁) p₃) =
      ∑ i : Fin 3,
        (B.ρ (frobeniusMultiplicativityCorrectionAction τ₁ τ₄ i)
          (frobeniusMultiplicativityCorrectionTerm B τ₁ p₁ p₃ p₄ i) -
          frobeniusMultiplicativityCorrectionTerm B τ₁ p₁ p₃ p₄ i) := by
  have hmul : B.ρ (τ₄ * τ₁) p₃ = B.ρ τ₄ (B.ρ τ₁ p₃) := by
    rw [map_mul]
    rfl
  rw [hmul]
  simp [frobeniusMultiplicativityCorrectionAction,
    frobeniusMultiplicativityCorrectionTerm, Fin.sum_univ_succ, map_sub]
  abel

end

end ClassFormation
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.NormalBasisGradedLifting
section
namespace LocalClassFieldTheory

open LocalFieldTheory

open CyclicCohomology

noncomputable section

universe u

open scoped BigOperators ValuativeRel
open IsNonarchimedeanLocalField
open CyclicCohomology.ProfiniteCohomology.Herbrand

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L]

theorem chosenNormalBasisPrincipalUnitLatticeClass_galoisGroup
    (n : Nat) (sigma : Gal(L / K)) (u : 𝒪[L]ˣ)
    (hu : u ∈ chosenNormalBasisPrincipalUnitSet K L n) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    letI := galoisGroupChosenNormalBasisLatticeSuccQuotDistribMulAction K L n
    chosenNormalBasisPrincipalUnitLatticeClass K L n (sigma • u)
        (galoisGroup_smul_mem_chosenNormalBasisPrincipalUnitSet
          (K := K) (L := L) n sigma hu) =
      sigma • chosenNormalBasisPrincipalUnitLatticeClass K L n u hu := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := galoisGroupChosenNormalBasisLatticeSuccQuotDistribMulAction K L n
  let y : chosenBaseUniformizerPowSubmodule K L n
      (chosenNormalBasisIntegerLattice K L) :=
    ⟨((((u : 𝒪[L]ˣ) : 𝒪[L]) - 1 : 𝒪[L]) : L), hu⟩
  let x : chosenNormalBasisIntegerLattice K L :=
    (chosenNormalBasisIntegerLatticeMulPowLinearEquiv K L n).symm y
  have hxy : chosenNormalBasisIntegerLatticeMulPowLinearEquiv K L n x = y :=
    (chosenNormalBasisIntegerLatticeMulPowLinearEquiv K L n).apply_symm_apply y
  rw [chosenNormalBasisPrincipalUnitLatticeClass,
    chosenNormalBasisPrincipalUnitLatticeClass]
  change chosenNormalBasisLatticeSuccQuotMk K L n _ =
    sigma • chosenNormalBasisLatticeSuccQuotMk K L n y
  rw [← hxy,
    galoisGroupChosenNormalBasisLatticeSuccQuotDistribMulAction_smul_mk_mulPow]
  apply congrArg (chosenNormalBasisLatticeSuccQuotMk K L n)
  apply Subtype.ext
  have hfield := chosenNormalBasisIntegerLatticeMulPowLinearEquiv_galoisGroup_apply_coe
    K L n sigma x
  rw [hxy] at hfield
  simpa [y, galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure_smul,
    map_sub, map_one] using hfield.symm

abbrev chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction
    (n : Nat) {Vn Vsucc : Subgroup 𝒪[L]ˣ} (hV : Vsucc ≤ Vn)
    (hVn : (Vn : Set 𝒪[L]ˣ) = chosenNormalBasisPrincipalUnitSet K L n)
    (hVsucc : (Vsucc : Set 𝒪[L]ˣ) =
      chosenNormalBasisPrincipalUnitSet K L (n + 1)) :
    MulDistribMulAction (Gal(L / K))
      (chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV) := by
  letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  letI := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction
    K L n Vn hVn
  change MulDistribMulAction (Gal(L / K))
    (Vn ⧸ chosenNormalBasisPrincipalUnitSuccSubgroup (L := L) hV)
  exact quotientMulDistribMulActionOfSubgroupStable
    (Gal(L / K)) Vn
    (chosenNormalBasisPrincipalUnitSuccSubgroup (L := L) hV) (by
      intro sigma a ha
      apply (mem_chosenNormalBasisPrincipalUnitSuccSubgroup_iff
        (L := L) hV (sigma • a)).2
      change (sigma • (a : 𝒪[L]ˣ)) ∈ (Vsucc : Set 𝒪[L]ˣ)
      rw [hVsucc]
      apply galoisGroup_smul_mem_chosenNormalBasisPrincipalUnitSet
        (K := K) (L := L) (n + 1) sigma
      rw [← hVsucc]
      exact (mem_chosenNormalBasisPrincipalUnitSuccSubgroup_iff
        (L := L) hV a).1 ha)

@[simp]
theorem chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction_smul_mk
    (n : Nat) {Vn Vsucc : Subgroup 𝒪[L]ˣ} (hV : Vsucc ≤ Vn)
    (hVn : (Vn : Set 𝒪[L]ˣ) = chosenNormalBasisPrincipalUnitSet K L n)
    (hVsucc : (Vsucc : Set 𝒪[L]ˣ) =
      chosenNormalBasisPrincipalUnitSet K L (n + 1))
    (sigma : Gal(L / K)) (u : Vn) :
    letI := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction
      K L n Vn hVn
    letI := chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction
      K L n hV hVn hVsucc
    sigma • chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV u =
      chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV (sigma • u) :=
  rfl

theorem chosenNormalBasisPrincipalUnitSuccQuotMulEquiv_galoisGroup
    (n : Nat) {Vn Vsucc : Subgroup 𝒪[L]ˣ} (hV : Vsucc ≤ Vn)
    (hVn : (Vn : Set 𝒪[L]ˣ) = chosenNormalBasisPrincipalUnitSet K L n)
    (hVsucc : (Vsucc : Set 𝒪[L]ˣ) =
      chosenNormalBasisPrincipalUnitSet K L (n + 1))
    (Phi : chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV ≃*
      Multiplicative (chosenNormalBasisLatticeSuccQuot K L n))
    (hPhi : ∀ u : Vn,
      Phi (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV u) =
        Multiplicative.ofAdd
          (chosenNormalBasisPrincipalUnitLatticeClass K L n (u : 𝒪[L]ˣ)
            (by exact hVn ▸ u.2)))
    (sigma : Gal(L / K))
    (q : chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV) :
    letI := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction
      K L n Vn hVn
    letI := chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction
      K L n hV hVn hVsucc
    letI := galoisGroupChosenNormalBasisLatticeSuccQuotDistribMulAction K L n
    letI := multiplicativeMulDistribMulActionOfDistribMulAction
      (Gal(L / K)) (chosenNormalBasisLatticeSuccQuot K L n)
    Phi (sigma • q) = sigma • Phi q := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  let := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction
    K L n Vn hVn
  let := chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction
    K L n hV hVn hVsucc
  let := galoisGroupChosenNormalBasisLatticeSuccQuotDistribMulAction K L n
  let := multiplicativeMulDistribMulActionOfDistribMulAction
    (Gal(L / K)) (chosenNormalBasisLatticeSuccQuot K L n)
  refine
    chosenNormalBasisPrincipalUnitSuccQuot.inductionOn
      (L := L) hV
      (motive := fun q => Phi (sigma • q) = sigma • Phi q)
      q ?_
  intro u
  rw [chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction_smul_mk,
    hPhi, hPhi]
  exact congrArg Multiplicative.ofAdd
    (chosenNormalBasisPrincipalUnitLatticeClass_galoisGroup
      (K := K) (L := L) n sigma (u : 𝒪[L]ˣ) (by exact hVn ▸ u.2))

theorem exists_chosenNormalBasisPrincipalUnit_h0_oneStep_lifting
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    ∃ c : Nat, ∀ k : Nat, c ≤ k → ∀ a : 𝒪[L]ˣ,
      a ∈ chosenNormalBasisPrincipalUnitSet K L k →
      (∀ sigma : Gal(L / K), sigma • a = a) →
      ∃ b a' : 𝒪[L]ˣ,
        b ∈ chosenNormalBasisPrincipalUnitSet K L k ∧
        a' ∈ chosenNormalBasisPrincipalUnitSet K L (k + 1) ∧
        (∀ sigma : Gal(L / K), sigma • a' = a') ∧
        a = tateNorm (Gal(L / K)) 𝒪[L]ˣ b * a' := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  rcases exists_chosenNormalBasisPrincipalUnitSuccQuotMulEquivLatticeSuccQuot
      (K := K) (L := L) with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro k hck a ha hfixed
  rcases hc k hck with
    ⟨Vn, Vsucc, hV, hVn, hVsucc, Phi, _hVnle, hPhi⟩
  let := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction
    K L k Vn hVn
  let := chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction
    K L k hV hVn hVsucc
  let := galoisGroupChosenNormalBasisLatticeSuccQuotDistribMulAction K L k
  let := multiplicativeMulDistribMulActionOfDistribMulAction
    (Gal(L / K)) (chosenNormalBasisLatticeSuccQuot K L k)
  let av : Vn := ⟨a, by
    change a ∈ (Vn : Set 𝒪[L]ˣ)
    rw [hVn]
    exact ha⟩
  let q : Multiplicative (chosenNormalBasisLatticeSuccQuot K L k) :=
    Phi (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av)
  have hqfixed : ∀ sigma : Gal(L / K), sigma • q = q := by
    intro sigma
    dsimp [q]
    calc
      sigma • Phi (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av) =
          Phi (sigma • chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av) :=
        (chosenNormalBasisPrincipalUnitSuccQuotMulEquiv_galoisGroup
          (K := K) (L := L) k hV hVn hVsucc Phi hPhi sigma _).symm
      _ = Phi (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV (sigma • av)) := by
        rw [chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction_smul_mk]
      _ = Phi (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av) := by
        congr 2
        apply Subtype.ext
        exact hfixed sigma
  let qfixed : fixedSubgroup (Gal(L / K))
      (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k)) :=
    ⟨q, hqfixed⟩
  have hH0 := chosenNormalBasisLatticeSuccQuot_herbrandH0_subsingleton K L k
  have hqone :
      QuotientGroup.mk'
          ((tateNormSubgroup (Gal(L / K))
            (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k))).subgroupOf
              (fixedSubgroup (Gal(L / K))
                (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k))))
          qfixed = 1 :=
    @Subsingleton.elim _ hH0 _ _
  have hqmem : q ∈ tateNormSubgroup (Gal(L / K))
      (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k)) := by
    have hm := (QuotientGroup.eq_one_iff _).1 hqone
    exact hm
  rcases hqmem with ⟨y, hy⟩
  rcases Phi.surjective y with ⟨qb, hqb⟩
  rcases chosenNormalBasisPrincipalUnitSuccQuotMk_surjective
      (L := L) hV qb with
    ⟨bv, hbvmk⟩
  change chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv = qb at hbvmk
  have hPhiNorm :
      Phi (tateNorm (Gal(L / K))
        (chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV)
        (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv)) = q := by
    calc
      Phi (tateNorm (Gal(L / K))
          (chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV)
          (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv)) =
          tateNorm (Gal(L / K))
            (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k))
            (Phi (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv)) :=
        map_tateNorm Phi.toMonoidHom
          (fun sigma z => chosenNormalBasisPrincipalUnitSuccQuotMulEquiv_galoisGroup
            (K := K) (L := L) k hV hVn hVsucc Phi hPhi sigma z) _
      _ = tateNorm (Gal(L / K))
          (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k)) y := by
        rw [hbvmk, hqb]
      _ = q := hy
  have hquotNorm :
      tateNorm (Gal(L / K))
          (chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV)
          (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv) =
        chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av := by
    apply Phi.injective
    simpa [q] using hPhiNorm
  let bn : Vn := tateNorm (Gal(L / K)) Vn bv
  have hmkbn : chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bn =
      chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av := by
    calc
      chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bn =
          tateNorm (Gal(L / K))
            (chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV)
            (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv) := by
        exact map_tateNorm
          (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV)
          (fun sigma z =>
            (chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction_smul_mk
              (K := K) (L := L) k hV hVn hVsucc sigma z).symm) bv
      _ = chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av := hquotNorm
  let aprimev : Vn := av / bn
  have haprimeSucc : (aprimev : 𝒪[L]ˣ) ∈ Vsucc := by
    apply (chosenNormalBasisPrincipalUnitSuccQuotMk_eq_one_iff
      (L := L) hV aprimev).1
    dsimp [aprimev]
    rw [map_div, hmkbn]
    simp
  have havfixed : ∀ sigma : Gal(L / K), sigma • av = av := by
    intro sigma
    apply Subtype.ext
    exact hfixed sigma
  have hbnfixed : ∀ sigma : Gal(L / K), sigma • bn = bn := by
    intro sigma
    exact smul_tateNorm_eq (G := Gal(L / K)) (A := Vn) sigma bv
  have haprimefixed : ∀ sigma : Gal(L / K), sigma • aprimev = aprimev := by
    intro sigma
    dsimp [aprimev]
    have ha' := havfixed sigma
    have hb' := hbnfixed sigma
    change (MulDistribMulAction.toMonoidHom Vn sigma) av = av at ha'
    change (MulDistribMulAction.toMonoidHom Vn sigma) bn = bn at hb'
    change (MulDistribMulAction.toMonoidHom Vn sigma) (av / bn) = av / bn
    rw [map_div, ha', hb']
  refine ⟨(bv : 𝒪[L]ˣ), (aprimev : 𝒪[L]ˣ), ?_, ?_, ?_, ?_⟩
  · exact hVn ▸ bv.2
  · exact hVsucc ▸ haprimeSucc
  · intro sigma
    exact congrArg (fun z : Vn => (z : 𝒪[L]ˣ)) (haprimefixed sigma)
  · have hbnval : (bn : 𝒪[L]ˣ) =
        tateNorm (Gal(L / K)) 𝒪[L]ˣ (bv : 𝒪[L]ˣ) := by
      exact map_tateNorm
        (chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) Vn)
        (fun sigma z => chosenNormalBasisPrincipalUnitSubgroupInclusion_equivariant
          (K := K) (L := L) k Vn hVn sigma z) bv
    change a = tateNorm (Gal(L / K)) 𝒪[L]ˣ (bv : 𝒪[L]ˣ) *
      (aprimev : 𝒪[L]ˣ)
    rw [← hbnval]
    dsimp [aprimev, av]
    simp

theorem exists_chosenNormalBasisPrincipalUnit_hMinusOne_oneStep_lifting
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    (g : Gal(L / K)) (hgen : ∀ sigma : Gal(L / K),
      sigma ∈ Subgroup.zpowers g) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    ∃ c : Nat, ∀ k : Nat, c ≤ k → ∀ a : 𝒪[L]ˣ,
      a ∈ chosenNormalBasisPrincipalUnitSet K L k →
      tateNorm (Gal(L / K)) 𝒪[L]ˣ a = 1 →
      ∃ b a' : 𝒪[L]ˣ,
        b ∈ chosenNormalBasisPrincipalUnitSet K L k ∧
        a' ∈ chosenNormalBasisPrincipalUnitSet K L (k + 1) ∧
        tateNorm (Gal(L / K)) 𝒪[L]ˣ a' = 1 ∧
        a = sigmaMinusOne (Gal(L / K)) 𝒪[L]ˣ g b * a' := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  rcases exists_chosenNormalBasisPrincipalUnitSuccQuotMulEquivLatticeSuccQuot
      (K := K) (L := L) with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro k hck a ha hnorm
  rcases hc k hck with
    ⟨Vn, Vsucc, hV, hVn, hVsucc, Phi, _hVnle, hPhi⟩
  let := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction
    K L k Vn hVn
  let := chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction
    K L k hV hVn hVsucc
  let := galoisGroupChosenNormalBasisLatticeSuccQuotDistribMulAction K L k
  let := multiplicativeMulDistribMulActionOfDistribMulAction
    (Gal(L / K)) (chosenNormalBasisLatticeSuccQuot K L k)
  let av : Vn := ⟨a, by
    change a ∈ (Vn : Set 𝒪[L]ˣ)
    rw [hVn]
    exact ha⟩
  have hnormv : tateNorm (Gal(L / K)) Vn av = 1 := by
    apply Subtype.ext
    have hmap := map_tateNorm
      (chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) Vn)
      (fun sigma z => chosenNormalBasisPrincipalUnitSubgroupInclusion_equivariant
        (K := K) (L := L) k Vn hVn sigma z) av
    change ((chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) Vn)
      (tateNorm (Gal(L / K)) Vn av) : 𝒪[L]ˣ) =
        tateNorm (Gal(L / K)) 𝒪[L]ˣ a at hmap
    rw [hnorm] at hmap
    exact hmap
  let q : Multiplicative (chosenNormalBasisLatticeSuccQuot K L k) :=
    Phi (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av)
  have hqnorm : tateNorm (Gal(L / K))
      (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k)) q = 1 := by
    dsimp [q]
    calc
      tateNorm (Gal(L / K))
          (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k))
          (Phi (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av)) =
          Phi (tateNorm (Gal(L / K))
            (chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV)
            (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av)) :=
        (map_tateNorm Phi.toMonoidHom
          (fun sigma z => chosenNormalBasisPrincipalUnitSuccQuotMulEquiv_galoisGroup
            (K := K) (L := L) k hV hVn hVsucc Phi hPhi sigma z) _).symm
      _ = Phi (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV
          (tateNorm (Gal(L / K)) Vn av)) := by
        congr 1
        exact (map_tateNorm
          (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV)
          (fun sigma z =>
            (chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction_smul_mk
              (K := K) (L := L) k hV hVn hVsucc sigma z).symm) av).symm
      _ = 1 := by rw [hnormv]; simp
  let qker : normKernelSubgroup (Gal(L / K))
      (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k)) :=
    ⟨q, hqnorm⟩
  have hHm := chosenNormalBasisLatticeSuccQuot_herbrandHMinusOne_subsingleton
    K L k g hgen
  have hqone :
      QuotientGroup.mk'
          ((augmentationSubgroup (Gal(L / K))
            (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k)) g).subgroupOf
              (normKernelSubgroup (Gal(L / K))
                (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k))))
          qker = 1 :=
    @Subsingleton.elim _ hHm _ _
  have hqmem : q ∈ augmentationSubgroup (Gal(L / K))
      (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k)) g := by
    have hm := (QuotientGroup.eq_one_iff _).1 hqone
    exact hm
  rcases hqmem with ⟨y, hy⟩
  rcases Phi.surjective y with ⟨qb, hqb⟩
  rcases chosenNormalBasisPrincipalUnitSuccQuotMk_surjective
      (L := L) hV qb with
    ⟨bv, hbvmk⟩
  change chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv = qb at hbvmk
  have hPhiCoboundary :
      Phi (sigmaMinusOne (Gal(L / K))
        (chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV) g
        (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv)) = q := by
    calc
      Phi (sigmaMinusOne (Gal(L / K))
          (chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV) g
          (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv)) =
          sigmaMinusOne (Gal(L / K))
            (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k)) g
            (Phi (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv)) :=
        map_sigmaMinusOne Phi.toMonoidHom
          (fun sigma z => chosenNormalBasisPrincipalUnitSuccQuotMulEquiv_galoisGroup
            (K := K) (L := L) k hV hVn hVsucc Phi hPhi sigma z) g _
      _ = sigmaMinusOne (Gal(L / K))
          (Multiplicative (chosenNormalBasisLatticeSuccQuot K L k)) g y := by
        rw [hbvmk, hqb]
      _ = q := hy
  have hquotCoboundary :
      sigmaMinusOne (Gal(L / K))
          (chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV) g
          (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv) =
        chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av := by
    apply Phi.injective
    simpa [q] using hPhiCoboundary
  let cobv : Vn := sigmaMinusOne (Gal(L / K)) Vn g bv
  have hmkcob : chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV cobv =
      chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av := by
    calc
      chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV cobv =
          sigmaMinusOne (Gal(L / K))
            (chosenNormalBasisPrincipalUnitSuccQuot (L := L) hV) g
            (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV bv) := by
        exact map_sigmaMinusOne
          (chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV)
          (fun sigma z =>
            (chosenNormalBasisPrincipalUnitSuccQuotMulDistribMulAction_smul_mk
              (K := K) (L := L) k hV hVn hVsucc sigma z).symm) g bv
      _ = chosenNormalBasisPrincipalUnitSuccQuotMk (L := L) hV av := hquotCoboundary
  let aprimev : Vn := av / cobv
  have haprimeSucc : (aprimev : 𝒪[L]ˣ) ∈ Vsucc := by
    apply (chosenNormalBasisPrincipalUnitSuccQuotMk_eq_one_iff
      (L := L) hV aprimev).1
    dsimp [aprimev]
    rw [map_div, hmkcob]
    simp
  have haprimeNormV : tateNorm (Gal(L / K)) Vn aprimev = 1 := by
    dsimp [aprimev, cobv]
    rw [div_eq_mul_inv, tateNorm_mul, tateNorm_inv, hnormv,
      tateNorm_sigmaMinusOne_eq_one]
    simp
  have haprimeNorm : tateNorm (Gal(L / K)) 𝒪[L]ˣ
      (aprimev : 𝒪[L]ˣ) = 1 := by
    have hmap := map_tateNorm
      (chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) Vn)
      (fun sigma z => chosenNormalBasisPrincipalUnitSubgroupInclusion_equivariant
        (K := K) (L := L) k Vn hVn sigma z) aprimev
    have hleft :
        chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) Vn
          (tateNorm (Gal(L / K)) Vn aprimev) = 1 :=
      (congrArg
        (chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) Vn)
        haprimeNormV).trans
          (chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) Vn).map_one
    exact (congrArg (tateNorm (Gal(L / K)) 𝒪[L]ˣ)
      (chosenNormalBasisPrincipalUnitSubgroupInclusion_apply
        (L := L) Vn aprimev)).symm.trans (hmap.symm.trans hleft)
  refine ⟨(bv : 𝒪[L]ˣ), (aprimev : 𝒪[L]ˣ), ?_, ?_, haprimeNorm, ?_⟩
  · exact hVn ▸ bv.2
  · exact hVsucc ▸ haprimeSucc
  · have hcobval : (cobv : 𝒪[L]ˣ) =
        sigmaMinusOne (Gal(L / K)) 𝒪[L]ˣ g (bv : 𝒪[L]ˣ) := by
      exact map_sigmaMinusOne
        (chosenNormalBasisPrincipalUnitSubgroupInclusion (L := L) Vn)
        (fun sigma z => chosenNormalBasisPrincipalUnitSubgroupInclusion_equivariant
          (K := K) (L := L) k Vn hVn sigma z) g bv
    change a = sigmaMinusOne (Gal(L / K)) 𝒪[L]ˣ g (bv : 𝒪[L]ˣ) *
      (aprimev : 𝒪[L]ˣ)
    rw [← hcobval]
    dsimp [aprimev, av]
    simp

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.NormalBasisRecursiveLifting
section
namespace LocalClassFieldTheory
open CyclicCohomology

open LocalFieldTheory

noncomputable section

universe u

open scoped ValuativeRel
open Filter IsNonarchimedeanLocalField
open CyclicCohomology.ProfiniteCohomology.Herbrand

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]

omit [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L] in
private theorem filteredCorrectionProduct_eq_chosenNormalBasisProduct
    (z : Nat → 𝒪[L]ˣ) (d : Nat) :
    filteredCorrectionProduct z d =
      chosenNormalBasisPrincipalUnitCorrectionProduct (L := L) z d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [filteredCorrectionProduct_succ,
        chosenNormalBasisPrincipalUnitCorrectionProduct_succ, ih]

theorem exists_chosenNormalBasisPrincipalUnit_fixed_is_tateNorm :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    ∃ c : Nat, ∀ n : Nat, c ≤ n → ∀ a : 𝒪[L]ˣ,
      a ∈ chosenNormalBasisPrincipalUnitSet K L n →
      (∀ sigma : Gal(L / K), sigma • a = a) →
      ∃ b : 𝒪[L]ˣ, b ∈ chosenNormalBasisPrincipalUnitSet K L n ∧
        a = tateNorm (Gal(L / K)) 𝒪[L]ˣ b := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  rcases exists_chosenNormalBasisPrincipalUnit_h0_oneStep_lifting
      (K := K) (L := L) with ⟨cStep, hStep⟩
  rcases exists_tendsto_chosenNormalBasisPrincipalUnitCorrectionProduct
      (K := K) (L := L) with ⟨cProd, hProd⟩
  rcases exists_chosenBaseUniformizerPow_chosenNormalBasisIntegerLattice_le_integerRingFieldSubmodule
      (K := K) (L := L) with ⟨b, hb⟩
  refine ⟨max cStep (max cProd (b + 1)), ?_⟩
  intro n hn a ha hfixed
  have hcStep : cStep ≤ n :=
    le_trans (le_max_left cStep (max cProd (b + 1))) hn
  have hrest : max cProd (b + 1) ≤ max cStep (max cProd (b + 1)) :=
    le_max_right cStep (max cProd (b + 1))
  have hcProd : cProd ≤ n :=
    le_trans (le_trans (le_max_left cProd (b + 1)) hrest) hn
  have hbn : b + 1 ≤ n :=
    le_trans (le_trans (le_max_right cProd (b + 1)) hrest) hn
  let P : Nat → 𝒪[L]ˣ → Prop := fun k x =>
    x ∈ chosenNormalBasisPrincipalUnitSet K L k
  let R : 𝒪[L]ˣ → Prop := fun x =>
    ∀ sigma : Gal(L / K), sigma • x = x
  let F : 𝒪[L]ˣ →* 𝒪[L]ˣ :=
    tateNormHom (G := Gal(L / K)) (A := 𝒪[L]ˣ)
  let initial : FilteredLiftState 𝒪[L]ˣ P R n 0 :=
    ⟨a, by simpa [P] using ha, hfixed⟩
  let step : ∀ i (s : FilteredLiftState 𝒪[L]ˣ P R n i),
      Nonempty (FilteredLiftStep 𝒪[L]ˣ P R F n i s) := by
    intro i s
    have hlevel : cStep ≤ n + i :=
      le_trans hcStep (Nat.le_add_right n i)
    rcases hStep (n + i) hlevel s.value (by simpa [P] using s.mem)
        (by simpa [R] using s.stable) with
      ⟨z, a', hz, ha', hfixed', heq⟩
    refine ⟨⟨z, ?_, ⟨a', ?_, ?_⟩, ?_⟩⟩
    · simpa [P] using hz
    · simpa [P, Nat.add_assoc] using ha'
    · simpa [R] using hfixed'
    · simpa [F] using heq
  let states : (i : Nat) → FilteredLiftState 𝒪[L]ˣ P R n i :=
    chosenFilteredLiftStateSequence 𝒪[L]ˣ P R F n initial step
  let z : Nat → 𝒪[L]ˣ :=
    chosenFilteredLiftCorrectionSequence 𝒪[L]ˣ P R F n initial step
  have hz (i : Nat) : z i ∈ chosenNormalBasisPrincipalUnitSet K L (n + i) := by
    exact chosenFilteredLiftCorrectionSequence_mem
      𝒪[L]ˣ P R F n initial step i
  rcases hProd n hcProd z hz with ⟨x, hx, hxmem⟩
  have hstates (i : Nat) :
      (states i).value ∈ chosenNormalBasisPrincipalUnitSet K L (n + i) := by
    exact (states i).mem
  have hrem : Tendsto
      (fun i : Nat => (((states i).value : 𝒪[L]ˣ) : 𝒪[L])) atTop
      (nhds (1 : 𝒪[L])) :=
    tendsto_chosenNormalBasisPrincipalUnitSequence_one_of_lattice_bound
      (K := K) (L := L) hb hbn (fun i => (states i).value) hstates
  have hnorm := tendsto_galoisGroupIntegerUnits_tateNorm_of_tendsto
    (K := K) (L := L)
    (fun d => chosenNormalBasisPrincipalUnitCorrectionProduct (L := L) z d) x hx
  have hrec (d : Nat) :
      a = tateNorm (Gal(L / K)) 𝒪[L]ˣ
          (chosenNormalBasisPrincipalUnitCorrectionProduct (L := L) z d) *
        (states d).value := by
    have h := filteredLift_initial_eq_correctionProduct_mul_state
      𝒪[L]ˣ P R F n initial step d
    rw [filteredCorrectionProduct_eq_chosenNormalBasisProduct
      (L := L) z d] at h
    simpa [initial, states, F] using h
  have hmul : Tendsto
      (fun d : Nat =>
        ((tateNorm (Gal(L / K)) 𝒪[L]ˣ
            (chosenNormalBasisPrincipalUnitCorrectionProduct (L := L) z d) :
          𝒪[L]ˣ) : 𝒪[L]) * (((states d).value : 𝒪[L]ˣ) : 𝒪[L]))
      atTop
      (nhds (((tateNorm (Gal(L / K)) 𝒪[L]ˣ x : 𝒪[L]ˣ) : 𝒪[L]) * 1)) :=
    hnorm.mul hrem
  have hconst : Tendsto (fun _d : Nat => ((a : 𝒪[L]ˣ) : 𝒪[L])) atTop
      (nhds ((a : 𝒪[L]ˣ) : 𝒪[L])) := tendsto_const_nhds
  have heqO : ((a : 𝒪[L]ˣ) : 𝒪[L]) =
      ((tateNorm (Gal(L / K)) 𝒪[L]ˣ x : 𝒪[L]ˣ) : 𝒪[L]) * 1 := by
    apply tendsto_nhds_unique hconst
    exact hmul.congr' (Eventually.of_forall (fun d => by
      simpa using congrArg (fun q : 𝒪[L]ˣ => (q : 𝒪[L])) (hrec d).symm))
  refine ⟨x, hxmem, ?_⟩
  apply Units.ext
  simpa using heqO

theorem exists_chosenNormalBasisPrincipalUnit_normOne_is_sigmaMinusOne
    (g : Gal(L / K)) (hgen : ∀ sigma : Gal(L / K),
      sigma ∈ Subgroup.zpowers g) :
    letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
    ∃ c : Nat, ∀ n : Nat, c ≤ n → ∀ a : 𝒪[L]ˣ,
      a ∈ chosenNormalBasisPrincipalUnitSet K L n →
      tateNorm (Gal(L / K)) 𝒪[L]ˣ a = 1 →
      ∃ b : 𝒪[L]ˣ, b ∈ chosenNormalBasisPrincipalUnitSet K L n ∧
        a = sigmaMinusOne (Gal(L / K)) 𝒪[L]ˣ g b := by
  let := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  rcases exists_chosenNormalBasisPrincipalUnit_hMinusOne_oneStep_lifting
      (K := K) (L := L) g hgen with ⟨cStep, hStep⟩
  rcases exists_tendsto_chosenNormalBasisPrincipalUnitCorrectionProduct
      (K := K) (L := L) with ⟨cProd, hProd⟩
  rcases exists_chosenBaseUniformizerPow_chosenNormalBasisIntegerLattice_le_integerRingFieldSubmodule
      (K := K) (L := L) with ⟨b, hb⟩
  refine ⟨max cStep (max cProd (b + 1)), ?_⟩
  intro n hn a ha hnorma
  have hcStep : cStep ≤ n :=
    le_trans (le_max_left cStep (max cProd (b + 1))) hn
  have hrest : max cProd (b + 1) ≤ max cStep (max cProd (b + 1)) :=
    le_max_right cStep (max cProd (b + 1))
  have hcProd : cProd ≤ n :=
    le_trans (le_trans (le_max_left cProd (b + 1)) hrest) hn
  have hbn : b + 1 ≤ n :=
    le_trans (le_trans (le_max_right cProd (b + 1)) hrest) hn
  let P : Nat → 𝒪[L]ˣ → Prop := fun k x =>
    x ∈ chosenNormalBasisPrincipalUnitSet K L k
  let R : 𝒪[L]ˣ → Prop := fun x =>
    tateNorm (Gal(L / K)) 𝒪[L]ˣ x = 1
  let F : 𝒪[L]ˣ →* 𝒪[L]ˣ :=
    sigmaMinusOneHom (G := Gal(L / K)) (A := 𝒪[L]ˣ) g
  let initial : FilteredLiftState 𝒪[L]ˣ P R n 0 :=
    ⟨a, by simpa [P] using ha, hnorma⟩
  let step : ∀ i (s : FilteredLiftState 𝒪[L]ˣ P R n i),
      Nonempty (FilteredLiftStep 𝒪[L]ˣ P R F n i s) := by
    intro i s
    have hlevel : cStep ≤ n + i :=
      le_trans hcStep (Nat.le_add_right n i)
    rcases hStep (n + i) hlevel s.value (by simpa [P] using s.mem)
        (by simpa [R] using s.stable) with
      ⟨z, a', hz, ha', hnorm', heq⟩
    refine ⟨⟨z, ?_, ⟨a', ?_, ?_⟩, ?_⟩⟩
    · simpa [P] using hz
    · simpa [P, Nat.add_assoc] using ha'
    · simpa [R] using hnorm'
    · simpa [F] using heq
  let states : (i : Nat) → FilteredLiftState 𝒪[L]ˣ P R n i :=
    chosenFilteredLiftStateSequence 𝒪[L]ˣ P R F n initial step
  let z : Nat → 𝒪[L]ˣ :=
    chosenFilteredLiftCorrectionSequence 𝒪[L]ˣ P R F n initial step
  have hz (i : Nat) : z i ∈ chosenNormalBasisPrincipalUnitSet K L (n + i) := by
    exact chosenFilteredLiftCorrectionSequence_mem
      𝒪[L]ˣ P R F n initial step i
  rcases hProd n hcProd z hz with ⟨x, hx, hxmem⟩
  have hstates (i : Nat) :
      (states i).value ∈ chosenNormalBasisPrincipalUnitSet K L (n + i) :=
    (states i).mem
  have hrem : Tendsto
      (fun i : Nat => (((states i).value : 𝒪[L]ˣ) : 𝒪[L])) atTop
      (nhds (1 : 𝒪[L])) :=
    tendsto_chosenNormalBasisPrincipalUnitSequence_one_of_lattice_bound
      (K := K) (L := L) hb hbn (fun i => (states i).value) hstates
  have hcob := tendsto_galoisGroupIntegerUnits_sigmaMinusOne_of_tendsto
    (K := K) (L := L) g
    (fun d => chosenNormalBasisPrincipalUnitCorrectionProduct (L := L) z d) x hx
  have hrec (d : Nat) :
      a = sigmaMinusOne (Gal(L / K)) 𝒪[L]ˣ g
          (chosenNormalBasisPrincipalUnitCorrectionProduct (L := L) z d) *
        (states d).value := by
    have h := filteredLift_initial_eq_correctionProduct_mul_state
      𝒪[L]ˣ P R F n initial step d
    rw [filteredCorrectionProduct_eq_chosenNormalBasisProduct
      (L := L) z d] at h
    simpa [initial, states, F] using h
  have hmul : Tendsto
      (fun d : Nat =>
        ((sigmaMinusOne (Gal(L / K)) 𝒪[L]ˣ g
            (chosenNormalBasisPrincipalUnitCorrectionProduct (L := L) z d) :
          𝒪[L]ˣ) : 𝒪[L]) * (((states d).value : 𝒪[L]ˣ) : 𝒪[L]))
      atTop
      (nhds (((sigmaMinusOne (Gal(L / K)) 𝒪[L]ˣ g x : 𝒪[L]ˣ) : 𝒪[L]) * 1)) :=
    hcob.mul hrem
  have hconst : Tendsto (fun _d : Nat => ((a : 𝒪[L]ˣ) : 𝒪[L])) atTop
      (nhds ((a : 𝒪[L]ˣ) : 𝒪[L])) := tendsto_const_nhds
  have heqO : ((a : 𝒪[L]ˣ) : 𝒪[L]) =
      ((sigmaMinusOne (Gal(L / K)) 𝒪[L]ˣ g x : 𝒪[L]ˣ) : 𝒪[L]) * 1 := by
    apply tendsto_nhds_unique hconst
    exact hmul.congr' (Eventually.of_forall (fun d => by
      simpa using congrArg (fun q : 𝒪[L]ˣ => (q : 𝒪[L])) (hrec d).symm))
  refine ⟨x, hxmem, ?_⟩
  apply Units.ext
  simpa using heqO

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.ClassFormation.NormalBasisCohomology
section
namespace LocalClassFieldTheory
open CyclicCohomology

open LocalFieldTheory

noncomputable section

universe u

open scoped ValuativeRel
open IsNonarchimedeanLocalField
open CyclicCohomology.ProfiniteCohomology.Herbrand

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]

theorem exists_chosenNormalBasisPrincipalUnit_herbrand_subsingleton
    (g : Gal(L / K))
    (hgen : ∀ sigma : Gal(L / K), sigma ∈ Subgroup.zpowers g) :
    ∃ c : Nat, ∀ n : Nat, c ≤ n →
      ∀ (V : Subgroup 𝒪[L]ˣ)
        (hV : (V : Set 𝒪[L]ˣ) = chosenNormalBasisPrincipalUnitSet K L n),
        letI := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction
          K L n V hV
        Subsingleton (HerbrandH0 (Gal(L / K)) V) ∧
          Subsingleton (HerbrandHMinusOne (Gal(L / K)) V g) := by
  rcases exists_chosenNormalBasisPrincipalUnit_fixed_is_tateNorm
      (K := K) (L := L) with ⟨c0, hc0⟩
  rcases exists_chosenNormalBasisPrincipalUnit_normOne_is_sigmaMinusOne
      (K := K) (L := L) g hgen with ⟨cm, hcm⟩
  refine ⟨max c0 cm, ?_⟩
  intro n hn V hV
  have hc0n : c0 ≤ n := le_trans (le_max_left c0 cm) hn
  have hcmn : cm ≤ n := le_trans (le_max_right c0 cm) hn
  let := chosenNormalBasisPrincipalUnitSubgroupMulDistribMulAction
    K L n V hV
  have hfixed : fixedSubgroup (Gal(L / K)) V ≤
      tateNormSubgroup (Gal(L / K)) V := by
    intro a ha
    have haSet : ((a : V) : 𝒪[L]ˣ) ∈ (V : Set 𝒪[L]ˣ) := (a : V).2
    have haLevel : ((a : V) : 𝒪[L]ˣ) ∈
        chosenNormalBasisPrincipalUnitSet K L n := by
      rw [← hV]
      exact haSet
    have haFixed : ∀ sigma : Gal(L / K),
        letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
        sigma • ((a : V) : 𝒪[L]ˣ) = ((a : V) : 𝒪[L]ˣ) := by
      intro sigma
      exact congrArg (fun z : V => (z : 𝒪[L]ˣ)) (ha sigma)
    rcases hc0 n hc0n ((a : V) : 𝒪[L]ˣ) haLevel haFixed with
      ⟨b, hb, hab⟩
    let bv : V := ⟨b, by
      change b ∈ (V : Set 𝒪[L]ˣ)
      rw [hV]
      exact hb⟩
    refine ⟨bv, ?_⟩
    apply Subtype.ext
    rw [tateNormHom_apply,
      chosenNormalBasisPrincipalUnitSubgroup_tateNorm_coe K L n V hV]
    exact hab.symm
  have hkernel : normKernelSubgroup (Gal(L / K)) V ≤
      augmentationSubgroup (Gal(L / K)) V g := by
    intro a ha
    have haLevel : ((a : V) : 𝒪[L]ˣ) ∈
        chosenNormalBasisPrincipalUnitSet K L n := by
      rw [← hV]
      exact (a : V).2
    have haNorm :
        letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
        tateNorm (Gal(L / K)) 𝒪[L]ˣ ((a : V) : 𝒪[L]ˣ) = 1 := by
      rw [← chosenNormalBasisPrincipalUnitSubgroup_tateNorm_coe K L n V hV]
      exact congrArg (fun z : V => (z : 𝒪[L]ˣ)) ha
    rcases hcm n hcmn ((a : V) : 𝒪[L]ˣ) haLevel haNorm with
      ⟨b, hb, hab⟩
    let bv : V := ⟨b, by
      change b ∈ (V : Set 𝒪[L]ˣ)
      rw [hV]
      exact hb⟩
    refine ⟨bv, ?_⟩
    apply Subtype.ext
    rw [sigmaMinusOneHom_apply,
      chosenNormalBasisPrincipalUnitSubgroup_sigmaMinusOne_coe K L n V hV]
    exact hab.symm
  exact ⟨
    herbrandH0_subsingleton_of_fixed_le_tateNormSubgroup hfixed,
    herbrandHMinusOne_subsingleton_of_normKernel_le_augmentationSubgroup
      g hkernel⟩

end
end LocalClassFieldTheory
end


-- ValuedFieldTheory.LocalField.Analytic.Arithmetic
section
namespace LocalFieldTheory.DiscreteValuationField

open Filter

section PadicLogArithmetic

variable {p n : ℕ}

theorem pow_padicValNat_le_self
    [Fact p.Prime] (hn : n ≠ 0) :
    p ^ padicValNat p n ≤ n :=
  by simpa only [Nat.padicValNat_def] using Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr hn) (pow_multiplicity_dvd p n)

theorem padicValNat_le_real_logb
    [Fact p.Prime] (n : ℕ) :
    (padicValNat p n : ℝ) ≤ Real.logb p n := by
  rw [Nat.padicValNat_def]
  exact
    (Nat.cast_le.mpr (multiplicity_le_nat_log (p := p) n)).trans
      (Real.natLog_le_logb n p)

theorem tendsto_nat_mul_const_sub_logb_atTop
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * c - Real.logb p n) atTop atTop := by
  have hhalf : 0 < c / 2 := by positivity
  have hsmall :
      (fun n : ℕ => Real.logb (p : ℝ) (n : ℝ)) =o[atTop]
        (fun n : ℕ => (n : ℝ)) := by
    simpa [Function.comp_def] using
      (Real.isLittleO_logb_id_atTop (b := (p : ℝ))).comp_tendsto
        tendsto_natCast_atTop_atTop
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        ‖Real.logb (p : ℝ) (n : ℝ)‖ ≤
          (c / 2) * ‖(n : ℝ)‖ :=
    hsmall.def hhalf
  have hle :
      (fun n : ℕ => (c / 2) * (n : ℝ)) ≤ᶠ[atTop]
        (fun n : ℕ => (n : ℝ) * c - Real.logb (p : ℝ) (n : ℝ)) := by
    filter_upwards [hbound] with n hn
    have hnnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog_le :
        Real.logb (p : ℝ) (n : ℝ) ≤ (c / 2) * (n : ℝ) := by
      calc
        Real.logb (p : ℝ) (n : ℝ) ≤
            ‖Real.logb (p : ℝ) (n : ℝ)‖ :=
          le_abs_self _
        _ ≤ (c / 2) * ‖(n : ℝ)‖ := hn
        _ = (c / 2) * (n : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg hnnonneg]
    calc
      (c / 2) * (n : ℝ) =
          (n : ℝ) * c - (c / 2) * (n : ℝ) := by
        ring
      _ ≤ (n : ℝ) * c - Real.logb (p : ℝ) (n : ℝ) :=
        sub_le_sub_left hlog_le ((n : ℝ) * c)
  have hlin :
      Tendsto (fun n : ℕ => (c / 2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hhalf tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono' atTop hle hlin

theorem tendsto_nat_succ_mul_const_sub_logb_atTop
    {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * c - Real.logb p (n + 1))
      atTop atTop := by
  simpa [Function.comp_def] using
    (tendsto_nat_mul_const_sub_logb_atTop (p := p) hc).comp
      (tendsto_add_atTop_nat 1)

theorem tendsto_nat_succ_mul_const_sub_const_mul_logb_atTop
    {c C : ℝ} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ =>
        ((n + 1 : ℕ) : ℝ) * c -
          C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ))
      atTop atTop := by
  have hhalf : 0 < c / 2 := by positivity
  have htend :
      Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hsmall :
      (fun n : ℕ => C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ)) =o[atTop]
        (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) := by
    have hlog :
        (fun n : ℕ => Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ)) =o[atTop]
          (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) := by
      simpa [Function.comp_def] using
        (Real.isLittleO_logb_id_atTop (b := (p : ℝ))).comp_tendsto
          htend
    simpa using hlog.const_mul_left C
  have hbound :
      ∀ᶠ n : ℕ in atTop,
        ‖C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ)‖ ≤
          (c / 2) * ‖((n + 1 : ℕ) : ℝ)‖ :=
    hsmall.def hhalf
  have hle :
      (fun n : ℕ => (c / 2) * ((n + 1 : ℕ) : ℝ)) ≤ᶠ[atTop]
        (fun n : ℕ =>
          ((n + 1 : ℕ) : ℝ) * c -
            C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    filter_upwards [hbound] with n hn
    have hnnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlog_le :
        C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ) ≤
          (c / 2) * ((n + 1 : ℕ) : ℝ) := by
      calc
        C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ) ≤
            ‖C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ)‖ :=
          le_abs_self _
        _ ≤ (c / 2) * ‖((n + 1 : ℕ) : ℝ)‖ := hn
        _ = (c / 2) * ((n + 1 : ℕ) : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg hnnonneg]
    calc
      (c / 2) * ((n + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * c -
            (c / 2) * ((n + 1 : ℕ) : ℝ) := by
        ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * c -
          C * Real.logb (p : ℝ) ((n + 1 : ℕ) : ℝ) :=
        sub_le_sub_left hlog_le (((n + 1 : ℕ) : ℝ) * c)
  have hlin :
      Tendsto (fun n : ℕ => (c / 2) * ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hhalf htend
  exact tendsto_atTop_mono' atTop hle hlin

theorem tendsto_nat_mul_const_sub_padicValNat_factorial_atTop
    [Fact p.Prime] {c : ℝ} (hc : 1 < c) :
    Tendsto
      (fun n : ℕ => (n : ℝ) * c - (padicValNat p n.factorial : ℝ))
      atTop atTop := by
  have hpos : 0 < c - 1 := sub_pos.mpr hc
  have hsource :
      Tendsto (fun n : ℕ => (n : ℝ) * (c - 1)) atTop atTop := by
    simpa [mul_comm] using
      Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop
  have hle :
      (fun n : ℕ => (n : ℝ) * (c - 1)) ≤ᶠ[atTop]
        (fun n : ℕ =>
          (n : ℝ) * c - (padicValNat p n.factorial : ℝ)) := by
    exact Eventually.of_forall fun n => by
      have hdenNat : padicValNat p n.factorial ≤ n :=
        by simpa only [Nat.padicValNat_def] using multiplicity_factorial_le p n
      have hden : (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr hdenNat
      nlinarith
  exact tendsto_atTop_mono' atTop hle hsource

theorem padicValNat_factorial_digits
    [Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p n.factorial =
      Nat.ofDigits p (p.digits n) - (p.digits n).sum := by
  simpa [Nat.ofDigits_digits, Nat.padicValNat_def] using
    (Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) (Fact.out : Nat.Prime p))

theorem padicValNat_factorial_digits_sum
    [Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p n.factorial =
      ((p.digits n).mapIdx fun i a => a * p ^ i).sum -
        (p.digits n).sum := by
  simpa [Nat.ofDigits_eq_sum_mapIdx] using
    padicValNat_factorial_digits (p := p) n

theorem digits_sum_pos_of_ne_zero (hn : n ≠ 0) :
    0 < (p.digits n).sum := by
  by_contra hnot
  have hsum0 : (p.digits n).sum = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hnot)
  have hall : ∀ a ∈ p.digits n, a = 0 :=
    List.sum_eq_zero_iff.mp hsum0
  have hmapZero :
      (List.mapIdx (fun i a => a * p ^ i) (p.digits n)).sum = 0 := by
    apply List.sum_eq_zero
    intro b hb
    rw [List.mem_mapIdx] at hb
    rcases hb with ⟨i, hi, rfl⟩
    have hdigit : (p.digits n)[i] = 0 :=
      hall _ (List.getElem_mem hi)
    simp [hdigit]
  have hof : Nat.ofDigits p (p.digits n) = 0 := by
    simpa [Nat.ofDigits_eq_sum_mapIdx] using hmapZero
  have hn0 : n = 0 := by
    simpa [Nat.ofDigits_digits] using hof
  exact hn hn0

theorem sub_one_mul_padicValNat_factorial_le_sub_one
    [Fact p.Prime] (hn : n ≠ 0) :
    (p - 1) * padicValNat p n.factorial ≤ n - 1 := by
  rw [padicValNat_factorial_digits, Nat.ofDigits_digits]
  have hsumpos : 1 ≤ (p.digits n).sum :=
    Nat.succ_le_of_lt (digits_sum_pos_of_ne_zero (p := p) hn)
  omega

theorem padicValNat_factorial_div_sub_one_le_inv_sub_one
    [Fact p.Prime] (hn : 1 < n) :
    (padicValNat p n.factorial : ℚ) / ((n : ℚ) - 1) ≤
      1 / ((p : ℚ) - 1) := by
  have hpNat : Nat.Prime p := Fact.out
  have hp : (1 : ℚ) < p := by
    exact_mod_cast hpNat.one_lt
  have hpden : 0 < (p : ℚ) - 1 := by
    linarith
  have hnden : 0 < (n : ℚ) - 1 := by
    have hnq : (1 : ℚ) < n := by
      exact_mod_cast hn
    linarith
  have hNat :
      (p - 1) * padicValNat p n.factorial ≤ n - 1 :=
    sub_one_mul_padicValNat_factorial_le_sub_one
      (p := p) (n := n) (by omega)
  have hmul :
      ((p : ℚ) - 1) * (padicValNat p n.factorial : ℚ) ≤
        (n : ℚ) - 1 := by
    have hcast :
        (((p - 1) * padicValNat p n.factorial : ℕ) : ℚ) ≤
          ((n - 1 : ℕ) : ℚ) := by
      exact_mod_cast hNat
    have hpone : 1 ≤ p := hpNat.one_lt.le
    have hnone : 1 ≤ n := by omega
    simpa [Nat.cast_mul, Nat.cast_sub hpone, Nat.cast_sub hnone] using hcast
  field_simp [hnden.ne', hpden.ne']
  nlinarith

theorem padicValNat_factorial_le_sub_one_div_sub_one_real
    [Fact p.Prime] (hn : n ≠ 0) :
    (padicValNat p n.factorial : ℝ) ≤
      ((n : ℝ) - 1) / ((p : ℝ) - 1) := by
  have hpNat : Nat.Prime p := Fact.out
  have hp : (1 : ℝ) < p := by
    exact_mod_cast hpNat.one_lt
  have hpden : 0 < (p : ℝ) - 1 := by
    linarith
  have hNat :
      (p - 1) * padicValNat p n.factorial ≤ n - 1 :=
    sub_one_mul_padicValNat_factorial_le_sub_one
      (p := p) (n := n) hn
  have hmul :
      ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ) ≤
        (n : ℝ) - 1 := by
    have hcast :
        (((p - 1) * padicValNat p n.factorial : ℕ) : ℝ) ≤
          ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hNat
    have hpone : 1 ≤ p := hpNat.one_lt.le
    have hnone : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    simpa [Nat.cast_mul, Nat.cast_sub hpone, Nat.cast_sub hnone] using hcast
  exact (le_div_iff₀ hpden).2 (by simpa [mul_comm] using hmul)

theorem tendsto_nat_mul_const_sub_const_mul_padicValNat_factorial_atTop
    [Fact p.Prime] {c C : ℝ} (hC : 0 ≤ C)
    (hc : C / ((p : ℝ) - 1) < c) :
    Tendsto
      (fun n : ℕ =>
        (n : ℝ) * c - C * (padicValNat p n.factorial : ℝ))
      atTop atTop := by
  have hpNat : Nat.Prime p := Fact.out
  have hp : (1 : ℝ) < p := by
    exact_mod_cast hpNat.one_lt
  have hpden : 0 < (p : ℝ) - 1 := by
    linarith
  have hdelta : 0 < c - C / ((p : ℝ) - 1) := sub_pos.mpr hc
  have hsource :
      Tendsto
        (fun n : ℕ => (n : ℝ) * (c - C / ((p : ℝ) - 1)))
        atTop atTop := by
    simpa [mul_comm] using
      Tendsto.const_mul_atTop hdelta tendsto_natCast_atTop_atTop
  have hle :
      (fun n : ℕ => (n : ℝ) * (c - C / ((p : ℝ) - 1))) ≤ᶠ[atTop]
        (fun n : ℕ =>
          (n : ℝ) * c - C * (padicValNat p n.factorial : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hfac :=
      padicValNat_factorial_le_sub_one_div_sub_one_real
        (p := p) (n := n) hn0
    have hCfac :
        C * (padicValNat p n.factorial : ℝ) ≤
          C * (((n : ℝ) - 1) / ((p : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hfac hC
    have hCp_nonneg : 0 ≤ C / ((p : ℝ) - 1) :=
      div_nonneg hC hpden.le
    have hden_bound :
        C * (((n : ℝ) - 1) / ((p : ℝ) - 1)) ≤
          (n : ℝ) * (C / ((p : ℝ) - 1)) := by
      calc
        C * (((n : ℝ) - 1) / ((p : ℝ) - 1)) =
            ((n : ℝ) - 1) * (C / ((p : ℝ) - 1)) := by
          ring
        _ ≤ (n : ℝ) * (C / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hCp_nonneg
    calc
      (n : ℝ) * (c - C / ((p : ℝ) - 1)) =
          (n : ℝ) * c - (n : ℝ) * (C / ((p : ℝ) - 1)) := by
        ring
      _ ≤ (n : ℝ) * c - C * (padicValNat p n.factorial : ℝ) := by
        linarith [hCfac.trans hden_bound]
  exact tendsto_atTop_mono' atTop hle hsource

theorem exp_higher_term_integer_valuation_gt
    [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) {m : ℤ} (hm : 2 ≤ m) :
    m < (n : ℤ) * m - (padicValNat p n.factorial : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  have hdenNat :
      padicValNat p n.factorial + 1 ≤ n :=
    by simpa only [Nat.padicValNat_def] using Nat.succ_le_of_lt (multiplicity_factorial_lt_of_ne_zero p hn0)
  have hden : (padicValNat p n.factorial : ℤ) ≤ (n : ℤ) - 1 := by
    omega
  have hnsub : (1 : ℤ) ≤ (n : ℤ) - 1 := by
    omega
  have hmsub : (1 : ℤ) ≤ m - 1 := by
    omega
  have hpos : (0 : ℤ) < ((n : ℤ) - 1) * (m - 1) := by
    nlinarith
  nlinarith

theorem exp_higher_term_integer_valuation_gt_scaled
    [Fact p.Prime] {n e : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : (e : ℚ) / ((p : ℚ) - 1) < (m : ℚ)) :
    m < (n : ℤ) * m - (e : ℤ) * (padicValNat p n.factorial : ℤ) := by
  have hquot :=
    padicValNat_factorial_div_sub_one_le_inv_sub_one
      (p := p) (n := n) (by omega)
  have hnden : 0 < (n : ℚ) - 1 := by
    have hnq : (1 : ℚ) < n := by
      exact_mod_cast (by omega : 1 < n)
    linarith
  have he_nonneg : 0 ≤ (e : ℚ) := by
    positivity
  have hscaled_div :
      ((e : ℚ) * (padicValNat p n.factorial : ℚ)) /
          ((n : ℚ) - 1) ≤
        (e : ℚ) / ((p : ℚ) - 1) := by
    calc
      ((e : ℚ) * (padicValNat p n.factorial : ℚ)) /
          ((n : ℚ) - 1) =
          (e : ℚ) *
            ((padicValNat p n.factorial : ℚ) / ((n : ℚ) - 1)) := by
        ring
      _ ≤ (e : ℚ) * (1 / ((p : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left hquot he_nonneg
      _ = (e : ℚ) / ((p : ℚ) - 1) := by
        ring
  have hstrict :
      ((e : ℚ) * (padicValNat p n.factorial : ℚ)) /
          ((n : ℚ) - 1) < (m : ℚ) :=
    lt_of_le_of_lt hscaled_div hm
  have hdenlt :
      (e : ℚ) * (padicValNat p n.factorial : ℚ) <
        ((n : ℚ) - 1) * (m : ℚ) := by
    calc
      (e : ℚ) * (padicValNat p n.factorial : ℚ) =
          (((e : ℚ) * (padicValNat p n.factorial : ℚ)) /
              ((n : ℚ) - 1)) *
            ((n : ℚ) - 1) := by
        field_simp [hnden.ne']
      _ < (m : ℚ) * ((n : ℚ) - 1) :=
        mul_lt_mul_of_pos_right hstrict hnden
      _ = ((n : ℚ) - 1) * (m : ℚ) := by
        ring
  have hgoal :
      (m : ℚ) <
        (n : ℚ) * (m : ℚ) -
          (e : ℚ) * (padicValNat p n.factorial : ℚ) := by
    nlinarith
  have hgoal' :
      (m : ℚ) <
        (((n : ℤ) * m -
          (e : ℤ) * (padicValNat p n.factorial : ℤ) : ℤ) : ℚ) := by
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hgoal
  exact_mod_cast hgoal'

theorem padicValNat_div_sub_one_le_inv_sub_one
    [Fact p.Prime] (hn : 1 < n) :
    (padicValNat p n : ℚ) / ((n : ℚ) - 1) ≤
      1 / ((p : ℚ) - 1) := by
  let a := padicValNat p n
  have hpNat : Nat.Prime p := Fact.out
  have hp : (1 : ℚ) < p := by
    exact_mod_cast hpNat.one_lt
  have hpden : 0 < (p : ℚ) - 1 := by
    linarith
  have hnden : 0 < (n : ℚ) - 1 := by
    have hnq : (1 : ℚ) < n := by
      exact_mod_cast hn
    linarith
  have hpowNat : p ^ a ≤ n :=
    by simpa only [a, Nat.padicValNat_def] using Nat.le_of_dvd (lt_trans Nat.zero_lt_one hn) (pow_multiplicity_dvd p n)
  have hpow : (p : ℚ) ^ a ≤ (n : ℚ) := by
    exact_mod_cast hpowNat
  have hbern :
      (a : ℚ) ≤ (((p : ℚ) ^ a - 1) / ((p : ℚ) - 1)) :=
    Nat.cast_le_pow_sub_div_sub (α := ℚ) (a := (p : ℚ)) hp a
  have hsub :
      ((p : ℚ) ^ a - 1) / ((p : ℚ) - 1) ≤
        ((n : ℚ) - 1) / ((p : ℚ) - 1) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) hpden.le
  have hbound :
      (a : ℚ) ≤ ((n : ℚ) - 1) / ((p : ℚ) - 1) :=
    hbern.trans hsub
  calc
    (padicValNat p n : ℚ) / ((n : ℚ) - 1) =
        (a : ℚ) / ((n : ℚ) - 1) := rfl
    _ ≤ (((n : ℚ) - 1) / ((p : ℚ) - 1)) /
        ((n : ℚ) - 1) :=
      div_le_div_of_nonneg_right hbound hnden.le
    _ = 1 / ((p : ℚ) - 1) := by
      field_simp [hnden.ne', hpden.ne']

theorem padicValNat_lt_sub_one_mul_of_inv_sub_one_lt
    [Fact p.Prime] (hn : 1 < n) {c : ℚ}
    (hc : 1 / ((p : ℚ) - 1) < c) :
    (padicValNat p n : ℚ) < ((n : ℚ) - 1) * c := by
  have hnden : 0 < (n : ℚ) - 1 := by
    have hnq : (1 : ℚ) < n := by
      exact_mod_cast hn
    linarith
  have hquot :=
    padicValNat_div_sub_one_le_inv_sub_one (p := p) (n := n) hn
  have hstrict :
      (padicValNat p n : ℚ) / ((n : ℚ) - 1) < c :=
    lt_of_le_of_lt hquot hc
  calc
    (padicValNat p n : ℚ) =
        ((padicValNat p n : ℚ) / ((n : ℚ) - 1)) *
          ((n : ℚ) - 1) := by
      field_simp [hnden.ne']
    _ < c * ((n : ℚ) - 1) :=
      mul_lt_mul_of_pos_right hstrict hnden
    _ = ((n : ℚ) - 1) * c := by
      ring

theorem sub_padicValNat_pos_of_inv_sub_one_lt
    [Fact p.Prime] (hn : 1 < n) {c : ℚ}
    (hc : 1 / ((p : ℚ) - 1) < c) :
    0 < (n : ℚ) * c - (padicValNat p n : ℚ) := by
  have hpNat : Nat.Prime p := Fact.out
  have hpden : 0 < (p : ℚ) - 1 := by
    have hp : (1 : ℚ) < p := by
      exact_mod_cast hpNat.one_lt
    linarith
  have hcpos : 0 < c :=
    (one_div_pos.mpr hpden).trans hc
  have hlt :=
    padicValNat_lt_sub_one_mul_of_inv_sub_one_lt
      (p := p) (n := n) hn hc
  have hstep : ((n : ℚ) - 1) * c < (n : ℚ) * c := by
    nlinarith
  exact sub_pos.mpr (hlt.trans hstep)

theorem log_higher_term_integer_valuation_gt
    [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : 1 / ((p : ℚ) - 1) < (m : ℚ)) :
    m < (n : ℤ) * m - (padicValNat p n : ℤ) := by
  have hlt :=
    padicValNat_lt_sub_one_mul_of_inv_sub_one_lt
      (p := p) (n := n) (by omega) (c := (m : ℚ)) hm
  have hgoal :
      (m : ℚ) < (n : ℚ) * (m : ℚ) - (padicValNat p n : ℚ) := by
    nlinarith
  have hgoal' :
      (m : ℚ) <
        (((n : ℤ) * m - (padicValNat p n : ℤ) : ℤ) : ℚ) := by
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hgoal
  exact_mod_cast hgoal'

theorem log_higher_term_integer_valuation_gt_scaled
    [Fact p.Prime] {n e : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm : (e : ℚ) / ((p : ℚ) - 1) < (m : ℚ)) :
    m < (n : ℤ) * m - (e : ℤ) * (padicValNat p n : ℤ) := by
  have hquot :=
    padicValNat_div_sub_one_le_inv_sub_one
      (p := p) (n := n) (by omega)
  have hnden : 0 < (n : ℚ) - 1 := by
    have hnq : (1 : ℚ) < n := by
      exact_mod_cast (by omega : 1 < n)
    linarith
  have he_nonneg : 0 ≤ (e : ℚ) := by
    positivity
  have hscaled_div :
      ((e : ℚ) * (padicValNat p n : ℚ)) / ((n : ℚ) - 1) ≤
        (e : ℚ) / ((p : ℚ) - 1) := by
    calc
      ((e : ℚ) * (padicValNat p n : ℚ)) / ((n : ℚ) - 1) =
          (e : ℚ) * ((padicValNat p n : ℚ) / ((n : ℚ) - 1)) := by
        ring
      _ ≤ (e : ℚ) * (1 / ((p : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left hquot he_nonneg
      _ = (e : ℚ) / ((p : ℚ) - 1) := by
        ring
  have hstrict :
      ((e : ℚ) * (padicValNat p n : ℚ)) / ((n : ℚ) - 1) < (m : ℚ) :=
    lt_of_le_of_lt hscaled_div hm
  have hdenlt :
      (e : ℚ) * (padicValNat p n : ℚ) <
        ((n : ℚ) - 1) * (m : ℚ) := by
    calc
      (e : ℚ) * (padicValNat p n : ℚ) =
          (((e : ℚ) * (padicValNat p n : ℚ)) / ((n : ℚ) - 1)) *
            ((n : ℚ) - 1) := by
        field_simp [hnden.ne']
      _ < (m : ℚ) * ((n : ℚ) - 1) :=
        mul_lt_mul_of_pos_right hstrict hnden
      _ = ((n : ℚ) - 1) * (m : ℚ) := by
        ring
  have hgoal :
      (m : ℚ) <
        (n : ℚ) * (m : ℚ) -
          (e : ℚ) * (padicValNat p n : ℚ) := by
    nlinarith
  have hgoal' :
      (m : ℚ) <
        (((n : ℤ) * m -
          (e : ℤ) * (padicValNat p n : ℤ) : ℤ) : ℚ) := by
    simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hgoal
  exact_mod_cast hgoal'

end PadicLogArithmetic

theorem nat_div_gcd_eq_one_of_dvd {e e' : ℕ}
    (he : 0 < e) (hdiv : e ∣ e') :
    e / Nat.gcd e e' = 1 := by
  rw [Nat.gcd_eq_left hdiv, Nat.div_self he]

theorem nat_lcm_div_right_eq_div_gcd {a b : ℕ} (hb : 0 < b) :
    Nat.lcm a b / b = a / Nat.gcd a b := by
  calc
    Nat.lcm a b / b = (a * b / Nat.gcd a b) / b := by
      rfl
    _ = (a * (b / Nat.gcd a b)) / b := by
      rw [Nat.mul_div_assoc a (Nat.gcd_dvd_right a b)]
    _ = ((b / Nat.gcd a b) * a) /
          ((b / Nat.gcd a b) * Nat.gcd a b) := by
      rw [Nat.mul_comm a (b / Nat.gcd a b),
        Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
    _ = a / Nat.gcd a b := by
      rw [Nat.mul_div_mul_left]
      exact Nat.div_pos
        (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b))
        (Nat.gcd_pos_of_pos_right a hb)

theorem nat_lcm_div_left_eq_div_gcd {a b : ℕ} (ha : 0 < a) :
    Nat.lcm a b / a = b / Nat.gcd a b := by
  simpa [Nat.lcm_comm, Nat.gcd_comm] using
    (nat_lcm_div_right_eq_div_gcd (a := b) (b := a) ha)

theorem nat_div_gcd_dvd_of_lcm_dvd_mul_left {a b c : ℕ}
    (ha : 0 < a) (hdiv : Nat.lcm a b ∣ a * c) :
    b / Nat.gcd a b ∣ c := by
  have hquot : Nat.lcm a b / a ∣ c := by
    rcases hdiv with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left ha
    have hlcm : a * (Nat.lcm a b / a) = Nat.lcm a b := by
      rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_lcm_left a b)]
    calc
      a * c = Nat.lcm a b * q := hq
      _ = (a * (Nat.lcm a b / a)) * q := by
        rw [hlcm]
      _ = a * ((Nat.lcm a b / a) * q) := by
        rw [mul_assoc]
  simpa [nat_lcm_div_left_eq_div_gcd (a := a) (b := b) ha] using hquot

theorem nat_div_gcd_dvd_of_lcm_dvd_mul_right {a b c : ℕ}
    (hb : 0 < b) (hdiv : Nat.lcm a b ∣ c * b) :
    a / Nat.gcd b a ∣ c := by
  have hdiv' : Nat.lcm b a ∣ b * c := by
    simpa [Nat.lcm_comm, mul_comm] using hdiv
  exact nat_div_gcd_dvd_of_lcm_dvd_mul_left
    (a := b) (b := a) (c := c) hb hdiv'

theorem nat_eq_div_gcd_of_right_mul_eq_lcm {a b c : ℕ}
    (hb : 0 < b) (h : b * c = Nat.lcm a b) :
    c = a / Nat.gcd a b := by
  calc
    c = Nat.lcm a b / b := by
      exact Nat.eq_div_of_mul_eq_right (ne_of_gt hb) h
    _ = a / Nat.gcd a b :=
      nat_lcm_div_right_eq_div_gcd (a := a) (b := b) hb

theorem nat_eq_div_gcd_of_left_mul_eq_lcm {a b c : ℕ}
    (ha : 0 < a) (h : a * c = Nat.lcm a b) :
    c = b / Nat.gcd a b := by
  calc
    c = Nat.lcm a b / a := by
      exact Nat.eq_div_of_mul_eq_right (ne_of_gt ha) h
    _ = b / Nat.gcd a b :=
      nat_lcm_div_left_eq_div_gcd (a := a) (b := b) ha

theorem nat_dvd_div_gcd_of_right_mul_dvd_lcm {a b c : ℕ}
    (hb : 0 < b) (h : b * c ∣ Nat.lcm a b) :
    c ∣ a / Nat.gcd a b := by
  rcases h with ⟨q, hq⟩
  have hmul : b * (c * q) = Nat.lcm a b := by
    simpa [mul_assoc] using hq.symm
  have hquot : c * q = Nat.lcm a b / b :=
    Nat.eq_div_of_mul_eq_right (ne_of_gt hb) hmul
  exact ⟨q, by
    rw [← nat_lcm_div_right_eq_div_gcd (a := a) (b := b) hb]
    exact hquot.symm⟩

theorem nat_dvd_div_gcd_of_left_mul_dvd_lcm {a b c : ℕ}
    (ha : 0 < a) (h : a * c ∣ Nat.lcm a b) :
    c ∣ b / Nat.gcd a b := by
  rcases h with ⟨q, hq⟩
  have hmul : a * (c * q) = Nat.lcm a b := by
    simpa [mul_assoc] using hq.symm
  have hquot : c * q = Nat.lcm a b / a :=
    Nat.eq_div_of_mul_eq_right (ne_of_gt ha) hmul
  exact ⟨q, by
    rw [← nat_lcm_div_left_eq_div_gcd (a := a) (b := b) ha]
    exact hquot.symm⟩

theorem nat_abhyankar_quotient_eq_of_right_mul_eq_lcm {e e' eTop : ℕ}
    (he' : 0 < e') (h : e' * eTop = Nat.lcm e e') :
    eTop = e / Nat.gcd e e' :=
  nat_eq_div_gcd_of_right_mul_eq_lcm (a := e) (b := e') (c := eTop) he' h

theorem nat_abhyankar_quotient_dvd_of_right_mul_dvd_lcm {e e' eTop : ℕ}
    (he' : 0 < e') (h : e' * eTop ∣ Nat.lcm e e') :
    eTop ∣ e / Nat.gcd e e' :=
  nat_dvd_div_gcd_of_right_mul_dvd_lcm
    (a := e) (b := e') (c := eTop) he' h

theorem nat_abhyankar_quotient_eq_one_of_dvd {e e' : ℕ}
    (he : 0 < e) (hdiv : e ∣ e') :
    e / Nat.gcd e e' = 1 :=
  nat_div_gcd_eq_one_of_dvd he hdiv

theorem nat_abhyankar_index_eq_one_of_right_mul_eq_lcm_of_dvd
    {e e' eTop : ℕ} (he : 0 < e) (he' : 0 < e')
    (hdiv : e ∣ e') (h : e' * eTop = Nat.lcm e e') :
    eTop = 1 := by
  rw [nat_abhyankar_quotient_eq_of_right_mul_eq_lcm he' h,
    nat_abhyankar_quotient_eq_one_of_dvd he hdiv]

end LocalFieldTheory.DiscreteValuationField
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.SeparableUnitsNorm
section
namespace LocalClassFieldTheory
open RamificationTheory KummerTheory

open LocalFieldTheory

open ClassFormation CyclicCohomology

noncomputable section

open scoped BigOperators

variable (K : Type) (Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
  [IsGalois K Ω]

def baseUnitsEquivGaloisAmbientFixed :
    Additive Kˣ ≃+ ambientFixedAddSubgroup
      (galoisAmbientUnitsRep K Ω)
      (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)) := by
  let eBot : Additive Kˣ ≃+
      Additive (⊥ : IntermediateField K Ω)ˣ :=
    MulEquiv.toAdditive
      (Units.mapEquiv (IntermediateField.botEquiv K Ω).symm.toMulEquiv)
  exact eBot.trans
    (intermediateFieldUnitsEquivGaloisFixed K Ω ⊥)

@[simp]
theorem baseUnitsEquivGaloisAmbientFixed_val (x : Kˣ) :
    ((Additive.toMul
      ((baseUnitsEquivGaloisAmbientFixed K Ω (Additive.ofMul x)).1 :
        Additive Ωˣ) : Ωˣ) : Ω) = algebraMap K Ω (x : K) := by
  rfl

section FiniteGaloisIntermediate

variable (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]

noncomputable instance baseFixingExtensionQuotient_finite :
    Finite ((closedFixingSubgroup K Ω
        (⊥ : IntermediateField K Ω)).toSubgroup ⧸
      extensionSubgroup
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E)
        (fixingSubgroupLeBase K Ω E)) :=
  (baseFixingExtensionQuotientEquivGaloisGroup K Ω E).toEquiv.finite_iff.mpr
    inferInstance

omit [FiniteDimensional K E] in

theorem relativeCosetAction_intermediateFieldUnit_val
    (x : Eˣ)
    (q : (closedFixingSubgroup K Ω
        (⊥ : IntermediateField K Ω)).toSubgroup ⧸
      extensionSubgroup
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E)
        (fixingSubgroupLeBase K Ω E)) :
    ((Additive.toMul
      (relativeCosetAction (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
        (intermediateFieldUnitsEquivGaloisFixed K Ω E
          (Additive.ofMul x)) q) : Ωˣ) : Ω) =
      E.val ((baseFixingExtensionQuotientEquivGaloisGroup K Ω E q) (x : E)) := by
  refine Quotient.inductionOn' q ?_
  intro σ
  rw [relativeCosetAction_mk]
  change σ.1 (E.val (x : E)) =
    E.val ((baseFixingExtensionQuotientEquivGaloisGroup K Ω E
      (QuotientGroup.mk' _ σ)) (x : E))
  have hq :
      baseFixingExtensionQuotientEquivAmbient K Ω E
          (QuotientGroup.mk' _ σ) =
        QuotientGroup.mk' (closedFixingSubgroup K Ω E).toSubgroup σ.1 := by
    rfl
  have hn := InfiniteGalois.normalAutEquivQuotient_apply
    (closedFixingSubgroup K Ω E) σ.1
  change InfiniteGalois.normalAutEquivQuotient (closedFixingSubgroup K Ω E)
      (QuotientGroup.mk' _ σ.1) = _ at hn
  rw [baseFixingExtensionQuotientEquivGaloisGroup, MulEquiv.trans_apply, hq,
    MulEquiv.trans_apply, hn, AlgEquiv.autCongr_apply]
  simp only [AlgEquiv.trans_apply, IntermediateField.equivOfEq_symm,
    IntermediateField.equivOfEq_apply]
  change σ.1 (E.val (x : E)) =
    (((AlgEquiv.restrictNormalHom
      (IntermediateField.fixedField
        (closedFixingSubgroup K Ω E).toSubgroup) σ.1)
      ⟨E.val (x : E), _⟩ : IntermediateField.fixedField
        (closedFixingSubgroup K Ω E).toSubgroup) : Ω)
  rw [AlgEquiv.restrictNormalHom_apply]

theorem relativeNorm_intermediateFieldUnit_val (x : Eˣ) :
    ((Additive.toMul
      ((relativeNorm (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
        (intermediateFieldUnitsEquivGaloisFixed K Ω E
          (Additive.ofMul x))).1 : Additive Ωˣ) : Ωˣ) : Ω) =
      algebraMap K Ω (Algebra.norm K (x : E)) := by
  let Q := (closedFixingSubgroup K Ω
      (⊥ : IntermediateField K Ω)).toSubgroup ⧸
    extensionSubgroup
      (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
      (closedFixingSubgroup K Ω E)
      (fixingSubgroupLeBase K Ω E)
  let := Fintype.ofFinite Q
  change
    ((Additive.toMul
      (relativeNormValue (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
        (intermediateFieldUnitsEquivGaloisFixed K Ω E
          (Additive.ofMul x))) : Ωˣ) : Ω) = _
  rw [relativeNormValue]
  let action : Q → Additive Ωˣ := fun q =>
    relativeCosetAction (galoisAmbientUnitsRep K Ω)
      (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
      (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
      (intermediateFieldUnitsEquivGaloisFixed K Ω E
        (Additive.ofMul x)) q
  change (↑(Additive.toMul (∑ q : Q, action q)) : Ω) = _
  rw [toMul_sum]
  change (Units.coeHom Ω) (∏ q : Q, Additive.toMul (action q)) = _
  rw [map_prod]
  change
    (∏ q : Q,
      ((Additive.toMul
        (relativeCosetAction (galoisAmbientUnitsRep K Ω)
          (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
          (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
          (intermediateFieldUnitsEquivGaloisFixed K Ω E
            (Additive.ofMul x)) q) : Ωˣ) : Ω)) = _
  calc
    _ = ∏ σ : Gal(E / K), E.val (σ (x : E)) := by
      exact Fintype.prod_equiv
        (baseFixingExtensionQuotientEquivGaloisGroup K Ω E).toEquiv
        (fun q : Q => ((Additive.toMul (action q) : Ωˣ) : Ω))
        (fun σ : Gal(E / K) => E.val (σ (x : E)))
        (relativeCosetAction_intermediateFieldUnit_val K Ω E x)
    _ = E.val (algebraMap K E (Algebra.norm K (x : E))) := by
      rw [Algebra.norm_eq_prod_automorphisms, map_prod]
    _ = algebraMap K Ω (Algebra.norm K (x : E)) := rfl

theorem relativeNorm_intermediateFieldUnit (x : Eˣ) :
    relativeNorm (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
        (intermediateFieldUnitsEquivGaloisFixed K Ω E
          (Additive.ofMul x)) =
      baseUnitsEquivGaloisAmbientFixed K Ω
        (Additive.ofMul (normUnits K E x)) := by
  apply Subtype.ext
  apply Additive.ext
  apply Units.ext
  exact relativeNorm_intermediateFieldUnit_val K Ω E x

theorem map_finiteNormSubgroup_eq_additiveNormSubgroup :
    (finiteNormSubgroup (galoisAmbientUnitsRep K Ω)
      (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
      (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)).map
        (baseUnitsEquivGaloisAmbientFixed K Ω).symm.toAddMonoidHom =
      additiveNormSubgroup K E := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases ha with ⟨b, rfl⟩
    let u : Eˣ := Additive.toMul
      ((intermediateFieldUnitsEquivGaloisFixed K Ω E).symm b)
    have hb :
        intermediateFieldUnitsEquivGaloisFixed K Ω E
            (Additive.ofMul u) = b := by
      change intermediateFieldUnitsEquivGaloisFixed K Ω E
          ((intermediateFieldUnitsEquivGaloisFixed K Ω E).symm b) = b
      exact (intermediateFieldUnitsEquivGaloisFixed K Ω E).apply_symm_apply b
    rw [← hb, relativeNorm_intermediateFieldUnit]
    change (baseUnitsEquivGaloisAmbientFixed K Ω).symm
      (baseUnitsEquivGaloisAmbientFixed K Ω
        (Additive.ofMul (normUnits K E u))) ∈ additiveNormSubgroup K E
    rw [(baseUnitsEquivGaloisAmbientFixed K Ω).symm_apply_apply]
    exact ⟨u, rfl⟩
  · intro hy
    change Additive.toMul y ∈ localNormSubgroup K E at hy
    rcases hy with ⟨u, hu⟩
    refine ⟨baseUnitsEquivGaloisAmbientFixed K Ω
      (Additive.ofMul (normUnits K E u)), ?_, ?_⟩
    · refine ⟨intermediateFieldUnitsEquivGaloisFixed K Ω E
        (Additive.ofMul u), ?_⟩
      exact relativeNorm_intermediateFieldUnit K Ω E u
    · change (baseUnitsEquivGaloisAmbientFixed K Ω).symm
        (baseUnitsEquivGaloisAmbientFixed K Ω
          (Additive.ofMul (normUnits K E u))) = y
      rw [(baseUnitsEquivGaloisAmbientFixed K Ω).symm_apply_apply]
      exact congrArg Additive.ofMul hu

def finiteNormQuotientEquivNormQuotient :
    FiniteNormQuotient (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E) ≃+
      Additive (NormQuotient K E) := by
  let S := finiteNormSubgroup (galoisAmbientUnitsRep K Ω)
    (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
    (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
  let normAdd : Additive Kˣ →+ Additive (NormQuotient K E) :=
    MonoidHom.toAdditive (normClass K E)
  let T := normAdd.ker
  let e := baseUnitsEquivGaloisAmbientFixed K Ω
  have hmap : S.map e.symm.toAddMonoidHom = T := by
    simpa [S, T, normAdd, e] using
      (map_finiteNormSubgroup_eq_additiveNormSubgroup K Ω E).trans
        (additiveNormSubgroup_eq_ker_quotient_map K E)
  have hforward : S ≤ AddSubgroup.comap e.symm.toAddMonoidHom T := by
    intro x hx
    change e.symm x ∈ T
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  have hinverse : T ≤ AddSubgroup.comap e.toAddMonoidHom S := by
    intro y hy
    change e y ∈ S
    have hy' : y ∈ S.map e.symm.toAddMonoidHom := by
      rw [hmap]
      exact hy
    rcases hy' with ⟨x, hx, hxy⟩
    have heq : e y = x := by
      apply e.symm.injective
      simpa using hxy.symm
    rw [heq]
    exact hx
  let f : (ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
      (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)) ⧸ S) →+
      (Additive Kˣ ⧸ T) :=
    QuotientAddGroup.map S T e.symm.toAddMonoidHom hforward
  let g : (Additive Kˣ ⧸ T) →+
      (ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)) ⧸ S) :=
    QuotientAddGroup.map T S e.toAddMonoidHom hinverse
  let modelEquiv :
      (ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
          (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)) ⧸ S) ≃+
        (Additive Kˣ ⧸ T) :=
    { toFun := f
      invFun := g
      left_inv := by
        intro q
        refine QuotientAddGroup.induction_on q ?_
        intro x
        change ↑(e (e.symm x)) = (↑x :
          ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
            (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω)) ⧸ S)
        rw [e.apply_symm_apply]
      right_inv := by
        intro q
        refine QuotientAddGroup.induction_on q ?_
        intro x
        change ↑(e.symm (e x)) = (↑x : Additive Kˣ ⧸ T)
        rw [e.symm_apply_apply]
      map_add' := f.map_add }
  let firstIso : (Additive Kˣ ⧸ T) ≃+ Additive (NormQuotient K E) :=
    QuotientAddGroup.quotientKerEquivOfSurjective normAdd
      (QuotientGroup.mk'_surjective (localNormSubgroup K E))
  exact (finiteNormQuotientConcreteEquiv (galoisAmbientUnitsRep K Ω)
    (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
    (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)).trans
      (modelEquiv.trans firstIso)

@[simp]
theorem finiteNormQuotientEquivNormQuotient_finiteNormClass
    (a : ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
      (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))) :
    finiteNormQuotientEquivNormQuotient K Ω E
        (finiteNormClass (galoisAmbientUnitsRep K Ω)
          (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
          (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E) a) =
      (MonoidHom.toAdditive (normClass K E))
        ((baseUnitsEquivGaloisAmbientFixed K Ω).symm a) := by
  let S := finiteNormSubgroup (galoisAmbientUnitsRep K Ω)
    (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
    (closedFixingSubgroup K Ω E) (fixingSubgroupLeBase K Ω E)
  let normAdd : Additive Kˣ →+ Additive (NormQuotient K E) :=
    MonoidHom.toAdditive (normClass K E)
  let T := normAdd.ker
  let e := baseUnitsEquivGaloisAmbientFixed K Ω
  have hmap : S.map e.symm.toAddMonoidHom = T := by
    simpa [S, T, normAdd, e] using
      (map_finiteNormSubgroup_eq_additiveNormSubgroup K Ω E).trans
        (additiveNormSubgroup_eq_ker_quotient_map K E)
  have hforward : S ≤ AddSubgroup.comap e.symm.toAddMonoidHom T := by
    intro x hx
    change e.symm x ∈ T
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  simp only [finiteNormQuotientEquivNormQuotient,
    finiteNormQuotientConcreteEquiv_finiteNormClass,
    AddEquiv.trans_apply,
    QuotientAddGroup.quotientKerEquivOfSurjective,
    QuotientAddGroup.quotientKerEquivOfRightInverse]
  change QuotientAddGroup.kerLift normAdd
      (QuotientAddGroup.map S T e.symm.toAddMonoidHom hforward
        (QuotientAddGroup.mk' S a)) = normAdd (e.symm a)
  rw [QuotientAddGroup.map_mk', QuotientAddGroup.kerLift_mk]
  rfl

end FiniteGaloisIntermediate

section EmbeddedFiniteGaloisExtension

variable (L : Type) [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]
  (i : L →ₐ[K] Ω)

noncomputable local instance embeddedFieldRangeFiniteDimensional :
    FiniteDimensional K (AlgHom.fieldRange i) :=
  (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional

noncomputable local instance embeddedFieldRangeIsGalois :
    IsGalois K (AlgHom.fieldRange i) :=
  IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField i)

omit [IsGalois K Ω] [FiniteDimensional K L] [IsGalois K L] in

theorem normUnits_embeddedExtensionAlgEquiv (x : Lˣ) :
    normUnits K (AlgHom.fieldRange i)
        (Units.mapEquiv (AlgEquiv.ofInjectiveField i).toMulEquiv x) =
      normUnits K L x := by
  apply Units.ext
  exact Algebra.norm_eq_of_algEquiv
    (AlgEquiv.ofInjectiveField i) (x : L)

omit [IsGalois K Ω] [FiniteDimensional K L] [IsGalois K L] in

theorem localNormSubgroup_fieldRange_eq :
    localNormSubgroup K (AlgHom.fieldRange i) = localNormSubgroup K L := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    let z : Lˣ := Units.mapEquiv
      (AlgEquiv.ofInjectiveField i).symm.toMulEquiv y
    refine ⟨z, ?_⟩
    have hz : Units.mapEquiv
        (AlgEquiv.ofInjectiveField i).toMulEquiv z = y := by
      exact (Units.mapEquiv
        (AlgEquiv.ofInjectiveField i).toMulEquiv).apply_symm_apply y
    rw [← hz, normUnits_embeddedExtensionAlgEquiv]
  · rintro ⟨x, rfl⟩
    refine ⟨Units.mapEquiv
      (AlgEquiv.ofInjectiveField i).toMulEquiv x, ?_⟩
    exact normUnits_embeddedExtensionAlgEquiv K Ω L i x

theorem relativeNorm_embeddedExtensionUnit (x : Lˣ) :
    relativeNorm (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω (AlgHom.fieldRange i))
        (fixingSubgroupLeBase K Ω (AlgHom.fieldRange i))
        (embeddedFieldUnitsEquivGaloisFixed K Ω L i (Additive.ofMul x)) =
      baseUnitsEquivGaloisAmbientFixed K Ω
        (Additive.ofMul (normUnits K L x)) := by
  let e : L ≃ₐ[K] i.fieldRange := AlgEquiv.ofInjectiveField i
  let y : i.fieldRangeˣ := Units.mapEquiv e.toMulEquiv x
  exact (relativeNorm_intermediateFieldUnit K Ω i.fieldRange y).trans
    (congrArg (fun u : Kˣ =>
      baseUnitsEquivGaloisAmbientFixed K Ω (Additive.ofMul u))
      (normUnits_embeddedExtensionAlgEquiv K Ω L i x))

def finiteNormQuotientEquivEmbeddedNormQuotient :
    FiniteNormQuotient (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
        (closedFixingSubgroup K Ω (AlgHom.fieldRange i))
        (fixingSubgroupLeBase K Ω (AlgHom.fieldRange i)) ≃+
      Additive (NormQuotient K L) :=
  (finiteNormQuotientEquivNormQuotient K Ω (AlgHom.fieldRange i)).trans
    (MulEquiv.toAdditive
      (normQuotientEquivOfNormSubgroupEq K (AlgHom.fieldRange i) L
        (localNormSubgroup_fieldRange_eq K Ω L i)))

@[simp]
theorem finiteNormQuotientEquivEmbeddedNormQuotient_finiteNormClass
    (a : ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω)
      (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))) :
    finiteNormQuotientEquivEmbeddedNormQuotient K Ω L i
        (finiteNormClass (galoisAmbientUnitsRep K Ω)
          (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
          (closedFixingSubgroup K Ω (AlgHom.fieldRange i))
          (fixingSubgroupLeBase K Ω (AlgHom.fieldRange i)) a) =
      (MulEquiv.toAdditive
        (normQuotientEquivOfNormSubgroupEq K (AlgHom.fieldRange i) L
          (localNormSubgroup_fieldRange_eq K Ω L i)))
        ((MonoidHom.toAdditive (normClass K (AlgHom.fieldRange i)))
          ((baseUnitsEquivGaloisAmbientFixed K Ω).symm a)) := by
  change (MulEquiv.toAdditive
      (normQuotientEquivOfNormSubgroupEq K (AlgHom.fieldRange i) L
        (localNormSubgroup_fieldRange_eq K Ω L i)))
      (finiteNormQuotientEquivNormQuotient K Ω (AlgHom.fieldRange i)
        (finiteNormClass (galoisAmbientUnitsRep K Ω)
          (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
          (closedFixingSubgroup K Ω (AlgHom.fieldRange i))
          (fixingSubgroupLeBase K Ω (AlgHom.fieldRange i)) a)) = _
  rw [finiteNormQuotientEquivNormQuotient_finiteNormClass]

end EmbeddedFiniteGaloisExtension

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FiniteAbstractFixedField
section
namespace LocalClassFieldTheory
open RamificationTheory KummerTheory CyclicCohomology

open ClassFormation

noncomputable section

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]

abbrev abstractFixedField (H : ClosedSubgroup (Gal(Ω / k))) :
    IntermediateField k Ω :=
  IntermediateField.fixedField H.toSubgroup

theorem closedFixingSubgroup_abstractFixedField_eq
    (H : ClosedSubgroup (Gal(Ω / k))) :
    closedFixingSubgroup k Ω (abstractFixedField k Ω H) = H := by
  ext σ
  change σ ∈ (abstractFixedField k Ω H).fixingSubgroup ↔ σ ∈ H
  rw [InfiniteGalois.fixingSubgroup_fixedField H]
  rfl

omit [IsGalois k Ω] in

theorem ambientQuotientFiniteOfAbstractFinite
    (H : ClosedSubgroup (Gal(Ω / k)))
    (hfinite : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(Ω / k))) H (le_baseField H))) :
    Finite (Gal(Ω / k) ⧸ H.toSubgroup) := by
  apply Nat.finite_of_card_ne_zero
  change H.toSubgroup.index ≠ 0
  rw [← Subgroup.relIndex_top_right]
  change (extensionSubgroup (baseField (Gal(Ω / k))) H
    (le_baseField H)).index ≠ 0
  exact @Subgroup.index_ne_zero_of_finite
    (baseField (Gal(Ω / k))).toSubgroup _
    (extensionSubgroup (baseField (Gal(Ω / k))) H (le_baseField H))
    hfinite

omit [IsGalois k Ω] in

theorem abstractFiniteClosedSubgroup_isOpen
    (H : ClosedSubgroup (Gal(Ω / k)))
    (hfinite : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(Ω / k))) H (le_baseField H))) :
    IsOpen H.carrier := by
  let : Finite (Gal(Ω / k) ⧸ H.toSubgroup) :=
    ambientQuotientFiniteOfAbstractFinite k Ω H hfinite
  let : Subgroup.FiniteIndex H.toSubgroup :=
    H.toSubgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex H.toSubgroup H.isClosed'

theorem abstractFixedField_finiteDimensional
    (H : ClosedSubgroup (Gal(Ω / k)))
    (hfinite : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(Ω / k))) H (le_baseField H))) :
    FiniteDimensional k (abstractFixedField k Ω H) := by
  apply (InfiniteGalois.isOpen_iff_finite
    (K := Ω) (abstractFixedField k Ω H)).1
  rw [InfiniteGalois.fixingSubgroup_fixedField H]
  exact abstractFiniteClosedSubgroup_isOpen k Ω H hfinite

omit [IsGalois k Ω] in

theorem abstractFixedField_le {K L : ClosedSubgroup (Gal(Ω / k))}
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    abstractFixedField k Ω K ≤ abstractFixedField k Ω L :=
  IntermediateField.fixedField_le hLK

def abstractSubgroupEquivGaloisGroup
    (H : ClosedSubgroup (Gal(Ω / k))) :
    H.toSubgroup ≃* Gal(Ω / abstractFixedField k Ω H) :=
  (MulEquiv.subgroupCongr
      (InfiniteGalois.fixingSubgroup_fixedField H).symm).trans
    (IntermediateField.fixingSubgroupEquiv (abstractFixedField k Ω H))

@[simp]
theorem abstractSubgroupEquivGaloisGroup_apply
    (H : ClosedSubgroup (Gal(Ω / k))) (σ : H.toSubgroup) (x : Ω) :
    abstractSubgroupEquivGaloisGroup k Ω H σ x = σ.1 x :=
  rfl

abbrev abstractRelativeFixedField
    {K L : ClosedSubgroup (Gal(Ω / k))}
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    IntermediateField (abstractFixedField k Ω K) Ω :=
  IntermediateField.extendScalars (abstractFixedField_le k Ω hLK)

theorem map_extensionSubgroup_abstractSubgroupEquiv
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup) :
    (extensionSubgroup K L hLK).map
        (abstractSubgroupEquivGaloisGroup k Ω K).toMonoidHom =
      (abstractRelativeFixedField k Ω hLK).fixingSubgroup := by
  ext τ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hσL : (σ.1 : Gal(Ω / k)) ∈ L :=
      (mem_extensionSubgroup_iff K L hLK σ).1 hσ
    have hfix : ∀ y ∈ abstractFixedField k Ω L, σ.1 y = y := by
      have hσfix : σ.1 ∈ (abstractFixedField k Ω L).fixingSubgroup := by
        rw [InfiniteGalois.fixingSubgroup_fixedField L]
        exact hσL
      exact (IntermediateField.mem_fixingSubgroup_iff
        (abstractFixedField k Ω L) σ.1).1 hσfix
    exact hfix x hx
  · intro hτ
    let σ : K.toSubgroup :=
      (abstractSubgroupEquivGaloisGroup k Ω K).symm τ
    refine ⟨σ, ?_, (abstractSubgroupEquivGaloisGroup k Ω K).apply_symm_apply τ⟩
    apply (mem_extensionSubgroup_iff K L hLK σ).2
    have hσfix : (σ.1 : Gal(Ω / k)) ∈
        (abstractFixedField k Ω L).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hτfix := (IntermediateField.mem_fixingSubgroup_iff
        (abstractRelativeFixedField k Ω hLK) τ).1 hτ x hx
      calc
        σ.1 x = abstractSubgroupEquivGaloisGroup k Ω K σ x :=
          (abstractSubgroupEquivGaloisGroup_apply k Ω K σ x).symm
        _ = τ x := by
          rw [show abstractSubgroupEquivGaloisGroup k Ω K σ = τ by
            exact (abstractSubgroupEquivGaloisGroup k Ω K).apply_symm_apply τ]
        _ = x := hτfix
    rw [InfiniteGalois.fixingSubgroup_fixedField L] at hσfix
    exact hσfix

theorem abstractRelativeFixingSubgroup_normal
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    (abstractRelativeFixedField k Ω hLK).fixingSubgroup.Normal := by
  have hmap : ((extensionSubgroup K L hLK).map
      (abstractSubgroupEquivGaloisGroup k Ω K).toMonoidHom).Normal :=
    hnormal.map (abstractSubgroupEquivGaloisGroup k Ω K).toMonoidHom
      (abstractSubgroupEquivGaloisGroup k Ω K).surjective
  rw [map_extensionSubgroup_abstractSubgroupEquiv k Ω K L hLK] at hmap
  exact hmap

theorem abstractRelativeFixedField_isGalois
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    IsGalois (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK) := by
  apply (InfiniteGalois.normal_iff_isGalois
    (abstractRelativeFixedField k Ω hLK)).1
  exact abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal

def abstractRelativeToAmbientQuotient
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    letI := abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
    K.toSubgroup →*
      Gal(Ω / abstractFixedField k Ω K) ⧸
        (abstractRelativeFixedField k Ω hLK).fixingSubgroup := by
  letI : (abstractRelativeFixedField k Ω hLK).fixingSubgroup.Normal :=
    abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
  exact (QuotientGroup.mk'
    (abstractRelativeFixedField k Ω hLK).fixingSubgroup).comp
      (abstractSubgroupEquivGaloisGroup k Ω K).toMonoidHom

theorem abstractRelativeToAmbientQuotient_ker
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    letI := abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
    (abstractRelativeToAmbientQuotient k Ω K L hLK hnormal).ker =
      extensionSubgroup K L hLK := by
  let : (abstractRelativeFixedField k Ω hLK).fixingSubgroup.Normal :=
    abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
  ext σ
  change
    QuotientGroup.mk' (abstractRelativeFixedField k Ω hLK).fixingSubgroup
        (abstractSubgroupEquivGaloisGroup k Ω K σ) = 1 ↔
      σ ∈ extensionSubgroup K L hLK
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  rw [← map_extensionSubgroup_abstractSubgroupEquiv k Ω K L hLK]
  constructor
  · rintro ⟨τ, hτ, hτσ⟩
    have : τ = σ :=
      (abstractSubgroupEquivGaloisGroup k Ω K).injective hτσ
    simpa [this] using hτ
  · intro hσ
    exact ⟨σ, hσ, rfl⟩

theorem abstractRelativeToAmbientQuotient_surjective
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    letI := abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
    Function.Surjective
      (abstractRelativeToAmbientQuotient k Ω K L hLK hnormal) := by
  let : (abstractRelativeFixedField k Ω hLK).fixingSubgroup.Normal :=
    abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
  intro q
  refine Quotient.inductionOn' q ?_
  intro τ
  refine ⟨(abstractSubgroupEquivGaloisGroup k Ω K).symm τ, ?_⟩
  change QuotientGroup.mk
    (abstractSubgroupEquivGaloisGroup k Ω K
      ((abstractSubgroupEquivGaloisGroup k Ω K).symm τ)) =
      QuotientGroup.mk τ
  rw [(abstractSubgroupEquivGaloisGroup k Ω K).apply_symm_apply]

def abstractExtensionQuotientEquivAmbient
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    letI := hnormal
    letI := abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
    K.toSubgroup ⧸ extensionSubgroup K L hLK ≃*
      Gal(Ω / abstractFixedField k Ω K) ⧸
        (abstractRelativeFixedField k Ω hLK).fixingSubgroup := by
  letI := hnormal
  letI : (abstractRelativeFixedField k Ω hLK).fixingSubgroup.Normal :=
    abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
  exact (QuotientGroup.quotientMulEquivOfEq
      (abstractRelativeToAmbientQuotient_ker
        k Ω K L hLK hnormal).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (abstractRelativeToAmbientQuotient k Ω K L hLK hnormal)
      (abstractRelativeToAmbientQuotient_surjective
        k Ω K L hLK hnormal))

def abstractExtensionQuotientEquivGaloisGroup
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal) :
    letI := hnormal
    K.toSubgroup ⧸ extensionSubgroup K L hLK ≃*
      Gal(abstractRelativeFixedField k Ω hLK / abstractFixedField k Ω K) := by
  letI := hnormal
  letI : (abstractRelativeFixedField k Ω hLK).fixingSubgroup.Normal :=
    abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
  let H : ClosedSubgroup (Gal(Ω / abstractFixedField k Ω K)) :=
    closedFixingSubgroup (abstractFixedField k Ω K) Ω
      (abstractRelativeFixedField k Ω hLK)
  letI : H.toSubgroup.Normal := by
    exact abstractRelativeFixingSubgroup_normal k Ω K L hLK hnormal
  exact (abstractExtensionQuotientEquivAmbient
      k Ω K L hLK hnormal).trans
    ((InfiniteGalois.normalAutEquivQuotient H).trans
      (AlgEquiv.autCongr
        (IntermediateField.equivOfEq
          (InfiniteGalois.fixedField_fixingSubgroup
            (abstractRelativeFixedField k Ω hLK)))))

theorem abstractFixedField_relativeFiniteDimensional
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hKfinite : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(Ω / k))) K (le_baseField K)))
    (hLKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)) :
    letI : Algebra (abstractFixedField k Ω K) (abstractFixedField k Ω L) :=
      RingHom.toAlgebra
        (IntermediateField.inclusion (abstractFixedField_le k Ω hLK))
    FiniteDimensional (abstractFixedField k Ω K)
      (abstractFixedField k Ω L) := by
  let : Algebra (abstractFixedField k Ω K) (abstractFixedField k Ω L) :=
    RingHom.toAlgebra
      (IntermediateField.inclusion (abstractFixedField_le k Ω hLK))
  let : IsScalarTower k (abstractFixedField k Ω K)
      (abstractFixedField k Ω L) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(Ω / k))) K (le_baseField K)) :=
    hKfinite
  let : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK) := hLKfinite
  let : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(Ω / k))) L (le_baseField L)) :=
    FiniteGaloisSubextension.finite_extension_trans hLK (le_baseField K)
  let : FiniteDimensional k (abstractFixedField k Ω L) :=
    abstractFixedField_finiteDimensional k Ω L inferInstance
  exact FiniteDimensional.right k
    (abstractFixedField k Ω K) (abstractFixedField k Ω L)

theorem abstractRelativeFixedField_finiteDimensional
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hKfinite : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(Ω / k))) K (le_baseField K)))
    (hLKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)) :
    FiniteDimensional (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK) := by
  let : Algebra (abstractFixedField k Ω K) (abstractFixedField k Ω L) :=
    RingHom.toAlgebra
      (IntermediateField.inclusion (abstractFixedField_le k Ω hLK))
  let : FiniteDimensional (abstractFixedField k Ω K)
      (abstractFixedField k Ω L) :=
    abstractFixedField_relativeFiniteDimensional
      k Ω K L hLK hKfinite hLKfinite
  let e : abstractFixedField k Ω L ≃ₗ[abstractFixedField k Ω K]
      abstractRelativeFixedField k Ω hLK :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finiteDimensional

theorem finiteAbstractExtension_degree_eq_finrank
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    (hKfinite : Finite ((baseField (Gal(Ω / k))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(Ω / k))) K (le_baseField K)))
    (hLKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)) :
    ((DegreeData.FiniteAbstractExtension.ofInclusion L K hLK).degree : ℕ) =
      Module.finrank (abstractFixedField k Ω K)
        (abstractRelativeFixedField k Ω hLK) := by
  let := hnormal
  let : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK) := hLKfinite
  let : FiniteDimensional (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK) :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K L hLK hKfinite hLKfinite
  let : IsGalois (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK) :=
    abstractRelativeFixedField_isGalois k Ω K L hLK hnormal
  calc
    ((DegreeData.FiniteAbstractExtension.ofInclusion L K hLK).degree : ℕ) =
        (extensionSubgroup K L hLK).index :=
      (DegreeData.FiniteAbstractExtension.ofInclusion L K hLK).extensionSubgroup_index_eq_degree.symm
    _ = Nat.card
        (K.toSubgroup ⧸ extensionSubgroup K L hLK) :=
      Subgroup.index_eq_card (extensionSubgroup K L hLK)
    _ = Nat.card (Gal(abstractRelativeFixedField k Ω hLK / abstractFixedField k Ω K)) :=
      Nat.card_congr
        (abstractExtensionQuotientEquivGaloisGroup
          k Ω K L hLK hnormal).toEquiv
    _ = Module.finrank (abstractFixedField k Ω K)
        (abstractRelativeFixedField k Ω hLK) :=
      IsGalois.card_aut_eq_finrank
        (abstractFixedField k Ω K)
        (abstractRelativeFixedField k Ω hLK)

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalTopology
section
open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace IdeleGroup

def infiniteMixedEmbedding (a : IdeleGroup K) :
    NumberField.mixedEmbedding.mixedSpace K :=
  NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K
    (a.1 : NumberField.InfiniteAdeleRing K)

theorem continuous_infiniteMixedEmbedding :
    Continuous (infiniteMixedEmbedding (K := K)) := by
  rw [show infiniteMixedEmbedding (K := K) = fun a =>
      (fun v : {w : InfinitePlace K // w.IsReal} =>
          NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
            v.2 ((a.1 : NumberField.InfiniteAdeleRing K) v),
       fun v : {w : InfinitePlace K // w.IsComplex} =>
          NumberField.InfinitePlace.Completion.extensionEmbedding v.1
            ((a.1 : NumberField.InfiniteAdeleRing K) v)) by
    funext a
    exact NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace_apply K _]
  apply Continuous.prodMk
  · apply continuous_pi
    intro v
    have hcomponent :
        Continuous (fun a : IdeleGroup K =>
          ((a.1 : NumberField.InfiniteAdeleRing K)
            (v : InfinitePlace K))) := by
      exact
        Units.continuous_val.comp
          (infiniteComponentContinuous
            (v : InfinitePlace K)).continuous
    exact
      (NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
        v.2).continuous.comp hcomponent
  · apply continuous_pi
    intro v
    have hcomponent :
        Continuous (fun a : IdeleGroup K =>
          ((a.1 : NumberField.InfiniteAdeleRing K)
            (v : InfinitePlace K))) := by
      exact
        Units.continuous_val.comp
          (infiniteComponentContinuous
            (v : InfinitePlace K)).continuous
    exact
      (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding
        v.1).continuous.comp hcomponent

@[simp]
theorem infiniteMixedEmbedding_principal (x : Kˣ) :
    infiniteMixedEmbedding (principalIdele K x) =
      NumberField.mixedEmbedding K (x : K) := by
  rw [infiniteMixedEmbedding,
    NumberField.InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  rfl

omit [NumberField K] in
theorem mixedEmbedding_one_mem_integerLattice :
    NumberField.mixedEmbedding K (1 : K) ∈
      NumberField.mixedEmbedding.integerLattice K := by
  change _ ∈ LinearMap.range _
  refine ⟨1, ?_⟩
  simp

theorem principal_infiniteMixedEmbedding_mem_integerLattice
    (x : Kˣ)
    (hx : principalIdele K x ∈
      integralAtFinitePlaces (K := K)) :
    infiniteMixedEmbedding (principalIdele K x) ∈
      NumberField.mixedEmbedding.integerLattice K := by
  have hker :
      fractionalIdeal (principalIdele K x) = 1 := by
    rw [← MonoidHom.mem_ker, fractionalIdeal_ker]
    exact hx
  have hprincipal :
      toPrincipalIdeal (𝓞 K) K x = 1 := by
    rw [← fractionalIdeal_principalIdele]
    exact hker
  have hxmem :
      (x : K) ∈
        (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [← show
      ((toPrincipalIdeal (𝓞 K) K x :
          FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 1 by
          exact congrArg Units.val hprincipal,
      coe_toPrincipalIdeal]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨y, hy⟩ :=
    (FractionalIdeal.mem_one_iff
      (nonZeroDivisors (𝓞 K))).mp hxmem
  rw [infiniteMixedEmbedding_principal]
  change _ ∈ LinearMap.range _
  refine ⟨y, ?_⟩
  change NumberField.mixedEmbedding K
      (algebraMap (𝓞 K) K y) =
    NumberField.mixedEmbedding K (x : K)
  rw [hy]

instance principalSubgroupDiscreteTopology :
    DiscreteTopology (principalSubgroup K) := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  let z : NumberField.mixedEmbedding.integerLattice K :=
    ⟨NumberField.mixedEmbedding K (1 : K),
      mixedEmbedding_one_mem_integerLattice (K := K)⟩
  have hzOpen :
      IsOpen ({z} :
        Set (NumberField.mixedEmbedding.integerLattice K)) :=
    isOpen_discrete _
  rw [isOpen_induced_iff] at hzOpen
  obtain ⟨U, hU, hUeq⟩ := hzOpen
  have hzU :
      (z : NumberField.mixedEmbedding.mixedSpace K) ∈ U := by
    have hz :
        z ∈ Subtype.val ⁻¹' U :=
      hUeq.symm ▸ Set.mem_singleton z
    exact hz
  let V : Set (IdeleGroup K) :=
    (integralAtFinitePlaces (K := K) : Set (IdeleGroup K)) ∩
      infiniteMixedEmbedding ⁻¹' U
  have hIntegralOpen :
      IsOpen
        ((integralAtFinitePlaces (K := K) :
          Subgroup (IdeleGroup K)) : Set (IdeleGroup K)) := by
    have h :=
      isOpen_supportedAt (K := K)
        (∅ : Finset (HeightOneSpectrum (𝓞 K)))
    simpa only [Finset.coe_empty, supportedAt_empty (K := K)] using h
  have hVOpen : IsOpen V :=
    hIntegralOpen.inter
      (hU.preimage continuous_infiniteMixedEmbedding)
  have hpreOpen :
      IsOpen
        (Subtype.val ⁻¹' V :
          Set (principalSubgroup K)) :=
    hVOpen.preimage continuous_subtype_val
  have hpre :
      (Subtype.val ⁻¹' V :
          Set (principalSubgroup K)) = {1} := by
    ext p
    constructor
    · intro hp
      change (p : IdeleGroup K) ∈ V at hp
      obtain ⟨x, hx⟩ := p.property
      have hxIntegral :
          principalIdele K x ∈
            integralAtFinitePlaces (K := K) := by
        rw [hx]
        exact hp.1
      let y : NumberField.mixedEmbedding.integerLattice K :=
        ⟨infiniteMixedEmbedding (principalIdele K x),
          principal_infiniteMixedEmbedding_mem_integerLattice x hxIntegral⟩
      have hyU :
          (y : NumberField.mixedEmbedding.mixedSpace K) ∈ U := by
        change infiniteMixedEmbedding (principalIdele K x) ∈ U
        rw [hx]
        exact hp.2
      have hySingleton : y ∈ ({z} :
          Set (NumberField.mixedEmbedding.integerLattice K)) := by
        rw [← hUeq]
        exact hyU
      have hyz : y = z := Set.mem_singleton_iff.mp hySingleton
      have hmix :
          NumberField.mixedEmbedding K (x : K) =
            NumberField.mixedEmbedding K (1 : K) := by
        simpa [y, z] using congrArg Subtype.val hyz
      have hxOne : x = 1 := by
        apply Units.ext
        exact NumberField.mixedEmbedding_injective K hmix
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      rw [← hx, hxOne, map_one]
      rfl
    · intro hp
      have hpOne : p = 1 := Set.mem_singleton_iff.mp hp
      subst p
      change (1 : IdeleGroup K) ∈ V
      constructor
      · exact (integralAtFinitePlaces (K := K)).one_mem
      · change infiniteMixedEmbedding (1 : IdeleGroup K) ∈ U
        rw [← map_one (principalIdele K),
          infiniteMixedEmbedding_principal]
        exact hzU
  rw [← hpre]
  exact hpreOpen

theorem principalSubgroup_isClosed :
    IsClosed
      ((principalSubgroup K :
        Subgroup (IdeleGroup K)) : Set (IdeleGroup K)) :=
  Subgroup.isClosed_of_discreteTopology

end IdeleGroup
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.IntegerValuation
section
noncomputable section

universe u

open WithZero
open scoped NNReal WithZero

namespace LocalFieldTheory.DiscreteValuationField

namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

noncomputable def ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ))) :
    MultiplicativeIntegerValuation Kˣ where
  val x := -WithZero.log (v (x : K))
  map_one := by
    simp
  map_mul x y := by
    have hx : v (x : K) ≠ 0 :=
      (Valuation.ne_zero_iff v).2 x.ne_zero
    have hy : v (y : K) ≠ 0 :=
      (Valuation.ne_zero_iff v).2 y.ne_zero
    change
      -WithZero.log (v ((x : K) * (y : K))) =
        -WithZero.log (v (x : K)) + -WithZero.log (v (y : K))
    rw [v.map_mul, WithZero.log_mul hx hy]
    ring

@[simp] theorem ofWithZeroValuation_val
    (v : Valuation K (WithZero (Multiplicative ℤ))) (x : Kˣ) :
    (ofWithZeroValuation v).val x = -WithZero.log (v (x : K)) :=
  rfl

theorem ofWithZeroValuation_val_eq_of_valuation_eq_exp_neg
    (v : Valuation K (WithZero (Multiplicative ℤ))) (x : Kˣ) {n : ℤ}
    (hx : v (x : K) = WithZero.exp (-n)) :
    (ofWithZeroValuation v).val x = n := by
  rw [ofWithZeroValuation_val, hx, WithZero.log_exp]
  ring

theorem ofWithZeroValuation_val_unit_mul_pow
    (v : Valuation K (WithZero (Multiplicative ℤ))) (u π : Kˣ) (n : ℕ)
    (hu : v (u : K) = 1)
    (hπ : v (π : K) = WithZero.exp (-1 : ℤ)) :
    (ofWithZeroValuation v).val (u * π ^ n) = n := by
  refine
    ofWithZeroValuation_val_eq_of_valuation_eq_exp_neg
      v (u * π ^ n) ?_
  simp [map_pow, hu, hπ, ← WithZero.exp_nsmul]

theorem ofWithZeroValuation_val_pow
    (v : Valuation K (WithZero (Multiplicative ℤ))) (π : Kˣ) (n : ℕ)
    (hπ : v (π : K) = WithZero.exp (-1 : ℤ)) :
    (ofWithZeroValuation v).val (π ^ n) = n := by
  simpa using
    ofWithZeroValuation_val_unit_mul_pow
      v 1 π n (by simp) hπ

theorem ofWithZeroValuation_val_natCast
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p n : ℕ} (hnK : (n : K) ≠ 0)
    (hnval : v (n : K) = WithZero.exp (-(padicValNat p n : ℤ))) :
    (ofWithZeroValuation v).val (Units.mk0 (n : K) hnK) =
      (padicValNat p n : ℤ) :=
  ofWithZeroValuation_val_eq_of_valuation_eq_exp_neg
    v (Units.mk0 (n : K) hnK) (by simpa using hnval)

theorem ofWithZeroValuation_val_natCast_scaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p n : ℕ} (e : ℕ) (hnK : (n : K) ≠ 0)
    (hnval :
      v (n : K) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n : ℤ)))) :
    (ofWithZeroValuation v).val (Units.mk0 (n : K) hnK) =
      (e : ℤ) * (padicValNat p n : ℤ) :=
  ofWithZeroValuation_val_eq_of_valuation_eq_exp_neg
    v (Units.mk0 (n : K) hnK)
    (n := (e : ℤ) * (padicValNat p n : ℤ)) (by simpa using hnval)

theorem ofWithZeroValuation_val_pow_div_natCast
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p n : ℕ} (x : Kˣ) (hnK : (n : K) ≠ 0)
    (hnval : v (n : K) = WithZero.exp (-(padicValNat p n : ℤ))) :
    (ofWithZeroValuation v).val
        (x ^ n / Units.mk0 (n : K) hnK) =
      (n : ℤ) * (ofWithZeroValuation v).val x -
        (padicValNat p n : ℤ) := by
  rw [(ofWithZeroValuation v).val_div, (ofWithZeroValuation v).val_pow,
    ofWithZeroValuation_val_natCast v hnK hnval]

theorem ofWithZeroValuation_val_pow_div_natCast_scaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p n : ℕ} (e : ℕ) (x : Kˣ) (hnK : (n : K) ≠ 0)
    (hnval :
      v (n : K) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n : ℤ)))) :
    (ofWithZeroValuation v).val
        (x ^ n / Units.mk0 (n : K) hnK) =
      (n : ℤ) * (ofWithZeroValuation v).val x -
        (e : ℤ) * (padicValNat p n : ℤ) := by
  rw [(ofWithZeroValuation v).val_div, (ofWithZeroValuation v).val_pow,
    ofWithZeroValuation_val_natCast_scaled v e hnK hnval]

theorem ofWithZeroValuation_val_pow_div_natCast_factorial
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p n : ℕ} (x : Kˣ)
    (hnK : (((n.factorial : ℕ) : K) ≠ 0))
    (hnval :
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ))) :
    (ofWithZeroValuation v).val
        (x ^ n /
          Units.mk0 (((n.factorial : ℕ) : K)) hnK) =
      (n : ℤ) * (ofWithZeroValuation v).val x -
        (padicValNat p n.factorial : ℤ) := by
  rw [(ofWithZeroValuation v).val_div, (ofWithZeroValuation v).val_pow,
    ofWithZeroValuation_val_natCast v hnK hnval]

theorem ofWithZeroValuation_val_pow_div_natCast_factorial_scaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p n : ℕ} (e : ℕ) (x : Kˣ)
    (hnK : (((n.factorial : ℕ) : K) ≠ 0))
    (hnval :
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ)))) :
    (ofWithZeroValuation v).val
        (x ^ n /
          Units.mk0 (((n.factorial : ℕ) : K)) hnK) =
      (n : ℤ) * (ofWithZeroValuation v).val x -
        (e : ℤ) * (padicValNat p n.factorial : ℤ) := by
  rw [(ofWithZeroValuation v).val_div, (ofWithZeroValuation v).val_pow,
    ofWithZeroValuation_val_natCast_scaled
      (v := v) (p := p) (n := n.factorial) e hnK hnval]

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalCore
section
open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology

noncomputable section

noncomputable local instance instanceFormalCore1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


universe u

open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

noncomputable def formalLogOnePlusProductArgumentMixedLeftChoices
    (q a b : ℕ) : Finset (Σ _ : Finset ℕ, Finset ℕ) :=
  ((Finset.range q).powersetCard (a + b - q)).sigma fun M =>
    ((Finset.range q \ M).powersetCard (q - b))

theorem formalLogOnePlusProductArgumentMixedLeftChoices_card
    (q a b : ℕ) :
    (formalLogOnePlusProductArgumentMixedLeftChoices q a b).card =
      Nat.choose q (a + b - q) *
        Nat.choose (q - (a + b - q)) (q - b) := by
  classical
  rw [formalLogOnePlusProductArgumentMixedLeftChoices, Finset.card_sigma]
  calc
    (∑ M ∈ (Finset.range q).powersetCard (a + b - q),
        ((Finset.range q \ M).powersetCard (q - b)).card)
        = ∑ M ∈ (Finset.range q).powersetCard (a + b - q),
            Nat.choose (q - (a + b - q)) (q - b) := by
          apply Finset.sum_congr rfl
          intro M hM
          rw [Finset.card_powersetCard]
          have hsub : M ⊆ Finset.range q :=
            (Finset.mem_powersetCard.mp hM).1
          have hcard : M.card = a + b - q :=
            (Finset.mem_powersetCard.mp hM).2
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
    _ = Nat.choose q (a + b - q) *
          Nat.choose (q - (a + b - q)) (q - b) := by
          rw [Finset.sum_const]
          simp [Finset.card_powersetCard]

theorem formalLogOnePlusProductArgument_toMixedLeft_mem
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl :
      l ∈ formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e) :
    (⟨formalLogOnePlusProductArgumentMixedPositions q l,
        formalLogOnePlusProductArgumentLeftPositions q l⟩ :
      Σ _ : Finset ℕ, Finset ℕ) ∈
      formalLogOnePlusProductArgumentMixedLeftChoices q
        (e (0 : Fin 2)) (e (1 : Fin 2)) := by
  rw [mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices] at hl
  rcases hl with ⟨_hprod, hlabel0, _hlabel1, hlabel2⟩
  rw [formalLogOnePlusProductArgumentMixedLeftChoices, Finset.mem_sigma]
  constructor
  · rw [Finset.mem_powersetCard]
    exact
      ⟨fun i hi => (Finset.mem_filter.mp hi).1,
        by
          rw [formalLogOnePlusProductArgumentMixedPositions_card, hlabel2]⟩
  · rw [Finset.mem_powersetCard]
    constructor
    · intro i hi
      rw [Finset.mem_sdiff]
      constructor
      · exact (Finset.mem_filter.mp hi).1
      · intro hmix
        have h0 :
            formalLogOnePlusProductArgumentBasicFactorLabel (l i) =
              (0 : Fin 3) :=
          (Finset.mem_filter.mp hi).2
        have h2 :
            formalLogOnePlusProductArgumentBasicFactorLabel (l i) =
              (2 : Fin 3) :=
          (Finset.mem_filter.mp hmix).2
        omega
    · rw [formalLogOnePlusProductArgumentLeftPositions_card, hlabel0]

theorem formalLogOnePlusProductArgument_fromMixedLeft_mem
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    {P : Σ _ : Finset ℕ, Finset ℕ}
    (hleft : e (0 : Fin 2) ≤ q) (hright : e (1 : Fin 2) ≤ q)
    (hsum : q ≤ e (0 : Fin 2) + e (1 : Fin 2))
    (hP :
      P ∈ formalLogOnePlusProductArgumentMixedLeftChoices q
        (e (0 : Fin 2)) (e (1 : Fin 2))) :
    formalLogOnePlusProductArgumentChoiceFromMixedLeft q P.1 P.2 ∈
      formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e := by
  rw [formalLogOnePlusProductArgumentMixedLeftChoices, Finset.mem_sigma] at hP
  rcases hP with ⟨hMmem, hLmem⟩
  rw [Finset.mem_powersetCard] at hMmem hLmem
  rcases hMmem with ⟨hMsub, hMcard⟩
  rcases hLmem with ⟨hLsub, hLcard⟩
  rw [mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_formalLogOnePlusProductArgumentBasicFactorProductChoices]
    refine ⟨?_, ?_⟩
    · exact Finsupp.support_onFinset_subset
    · intro i hi
      by_cases hMi : i ∈ P.1
      · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
          hMi, formalLogOnePlusProductArgumentBasicFactorMixed,
          formalLogOnePlusProductArgumentBasicFactor]
      · by_cases hLi : i ∈ P.2
        · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
            hMi, hLi, formalLogOnePlusProductArgumentBasicFactorLeft,
            formalLogOnePlusProductArgumentBasicFactor]
        · simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
            hMi, hLi, formalLogOnePlusProductArgumentBasicFactorRight,
            formalLogOnePlusProductArgumentBasicFactor]
  · rw [← formalLogOnePlusProductArgumentLeftPositions_card,
      formalLogOnePlusProductArgumentLeftPositions_choiceFromMixedLeft hLsub,
      hLcard]
  · rw [← formalLogOnePlusProductArgumentRightPositions_card]
    exact
      formalLogOnePlusProductArgumentRightPositions_choiceFromMixedLeft_card
        hMsub hMcard hLsub hLcard hleft hright hsum
  · rw [← formalLogOnePlusProductArgumentMixedPositions_card,
      formalLogOnePlusProductArgumentMixedPositions_choiceFromMixedLeft hMsub,
      hMcard]

theorem formalLogOnePlusProductArgument_from_to_choice
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl :
      l ∈ formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e) :
    formalLogOnePlusProductArgumentChoiceFromMixedLeft q
      (formalLogOnePlusProductArgumentMixedPositions q l)
      (formalLogOnePlusProductArgumentLeftPositions q l) = l := by
  rw [mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices] at hl
  rcases hl with ⟨hprod, _h0, _h1, _h2⟩
  rw [mem_formalLogOnePlusProductArgumentBasicFactorProductChoices] at hprod
  rcases hprod with ⟨hsupp, hbasic⟩
  ext i a
  by_cases hi : i ∈ Finset.range q
  · have hb := hbasic i hi
    by_cases h2 :
        formalLogOnePlusProductArgumentBasicFactorLabel (l i) =
          (2 : Fin 3)
    · have hmixed :
          l i = formalLogOnePlusProductArgumentBasicFactorMixed :=
        (formalLogOnePlusProductArgumentBasicFactorLabel_eq_two_iff_of_basic
          hb).1 h2
      simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
        formalLogOnePlusProductArgumentMixedPositions,
        formalLogOnePlusProductArgumentLeftPositions, hi, hmixed,
        formalLogOnePlusProductArgumentBasicFactorMixed]
    · by_cases h0 :
        formalLogOnePlusProductArgumentBasicFactorLabel (l i) =
          (0 : Fin 3)
      · have hleft :
            l i = formalLogOnePlusProductArgumentBasicFactorLeft := by
          simpa [formalLogOnePlusProductArgumentBasicFactorLeft] using
            (formalLogOnePlusProductArgumentBasicFactorLabel_eq_zero.1 h0)
        simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
          formalLogOnePlusProductArgumentMixedPositions,
          formalLogOnePlusProductArgumentLeftPositions, hi, hleft,
          formalLogOnePlusProductArgumentBasicFactorLeft]
      · have h1 :
          formalLogOnePlusProductArgumentBasicFactorLabel (l i) =
            (1 : Fin 3) := by
          generalize hlabel :
            formalLogOnePlusProductArgumentBasicFactorLabel (l i) = j
          fin_cases j
          · exact False.elim (h0 hlabel)
          · rfl
          · exact False.elim (h2 hlabel)
        have hright :
            l i = formalLogOnePlusProductArgumentBasicFactorRight := by
          simpa [formalLogOnePlusProductArgumentBasicFactorRight] using
            (formalLogOnePlusProductArgumentBasicFactorLabel_eq_one.1 h1)
        simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_mem hi,
          formalLogOnePlusProductArgumentMixedPositions,
          formalLogOnePlusProductArgumentLeftPositions, hi, hright,
          formalLogOnePlusProductArgumentBasicFactorRight]
  · have hli : l i = 0 := by
      exact Finsupp.notMem_support_iff.mp (fun hsup => hi (hsupp hsup))
    simp [formalLogOnePlusProductArgumentChoiceFromMixedLeft_apply_of_not_mem hi,
      hli]

theorem formalLogOnePlusProductArgument_to_from_pair
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    {P : Σ _ : Finset ℕ, Finset ℕ}
    (hP :
      P ∈ formalLogOnePlusProductArgumentMixedLeftChoices q
        (e (0 : Fin 2)) (e (1 : Fin 2))) :
    (⟨formalLogOnePlusProductArgumentMixedPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q P.1 P.2),
      formalLogOnePlusProductArgumentLeftPositions q
        (formalLogOnePlusProductArgumentChoiceFromMixedLeft q P.1 P.2)⟩ :
      Σ _ : Finset ℕ, Finset ℕ) = P := by
  rw [formalLogOnePlusProductArgumentMixedLeftChoices, Finset.mem_sigma] at hP
  rcases P with ⟨M, L⟩
  rcases hP with ⟨hMmem, hLmem⟩
  rw [Finset.mem_powersetCard] at hMmem hLmem
  rcases hMmem with ⟨hMsub, _hMcard⟩
  rcases hLmem with ⟨hLsub, _hLcard⟩
  simp [formalLogOnePlusProductArgumentMixedPositions_choiceFromMixedLeft hMsub,
    formalLogOnePlusProductArgumentLeftPositions_choiceFromMixedLeft hLsub]

theorem formalLogOnePlusProductArgumentBasicFactorLabelCountChoices_card_eq_mixedLeftChoices_card
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hleft : e (0 : Fin 2) ≤ q) (hright : e (1 : Fin 2) ≤ q)
    (hsum : q ≤ e (0 : Fin 2) + e (1 : Fin 2)) :
    (formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e).card =
      (formalLogOnePlusProductArgumentMixedLeftChoices q
        (e (0 : Fin 2)) (e (1 : Fin 2))).card := by
  refine Finset.card_bij'
    (fun l _ =>
      (⟨formalLogOnePlusProductArgumentMixedPositions q l,
        formalLogOnePlusProductArgumentLeftPositions q l⟩ :
        Σ _ : Finset ℕ, Finset ℕ))
    (fun P _ => formalLogOnePlusProductArgumentChoiceFromMixedLeft q P.1 P.2)
    ?_ ?_ ?_ ?_
  · intro l hl
    exact formalLogOnePlusProductArgument_toMixedLeft_mem hl
  · intro P hP
    exact formalLogOnePlusProductArgument_fromMixedLeft_mem
      hleft hright hsum hP
  · intro l hl
    exact formalLogOnePlusProductArgument_from_to_choice hl
  · intro P hP
    exact formalLogOnePlusProductArgument_to_from_pair hP

theorem formalLogOnePlusProductArgumentBasicFactorLabelCountChoices_subset_choices
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hleft : e (0 : Fin 2) ≤ q) (hright : e (1 : Fin 2) ≤ q)
    (hsum : q ≤ e (0 : Fin 2) + e (1 : Fin 2)) :
    formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e ⊆
      formalLogOnePlusProductArgumentBasicFactorChoices q e := by
  intro l hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorLabelCountChoices] at hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices]
  rcases hl with ⟨hprod, hlabel0, hlabel1, hlabel2⟩
  rw [mem_formalLogOnePlusProductArgumentBasicFactorProductChoices] at hprod
  rcases hprod with ⟨hsupp, hbasic⟩
  refine ⟨?_, hbasic⟩
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, hsupp⟩
  ext j
  fin_cases j
  · rw [Finsupp.finsetSum_apply]
    have hcoord :=
      formalLogOnePlusProductArgument_leftCoord_sum_eq_choiceCounts
        (q := q) (l := l) hbasic
    have hleftCount :
        formalLogOnePlusProductArgumentLeftChoiceCount q l =
          q - e (1 : Fin 2) := by
      rw [formalLogOnePlusProductArgument_leftChoiceCount_eq_labelCount_zero]
      exact hlabel0
    have hmixedCount :
        formalLogOnePlusProductArgumentMixedChoiceCount q l =
          e (0 : Fin 2) + e (1 : Fin 2) - q := by
      rw [formalLogOnePlusProductArgument_mixedChoiceCount_eq_labelCount_two
        hbasic]
      exact hlabel2
    have htarget :
        (∑ i ∈ Finset.range q, (l i) (0 : Fin 2)) =
          e (0 : Fin 2) := by
      rw [hcoord, hleftCount, hmixedCount]
      omega
    simpa using htarget
  · rw [Finsupp.finsetSum_apply]
    have hcoord :=
      formalLogOnePlusProductArgument_rightCoord_sum_eq_choiceCounts
        (q := q) (l := l) hbasic
    have hrightCount :
        formalLogOnePlusProductArgumentRightChoiceCount q l =
          q - e (0 : Fin 2) := by
      rw [formalLogOnePlusProductArgument_rightChoiceCount_eq_labelCount_one]
      exact hlabel1
    have hmixedCount :
        formalLogOnePlusProductArgumentMixedChoiceCount q l =
          e (0 : Fin 2) + e (1 : Fin 2) - q := by
      rw [formalLogOnePlusProductArgument_mixedChoiceCount_eq_labelCount_two
        hbasic]
      exact hlabel2
    have htarget :
        (∑ i ∈ Finset.range q, (l i) (1 : Fin 2)) =
          e (1 : Fin 2) := by
      rw [hcoord, hrightCount, hmixedCount]
      omega
    simpa using htarget

theorem formalLogOnePlusProductArgumentBasicFactorChoices_card_eq_choose_mul_choose
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hleft : e (0 : Fin 2) ≤ q) (hright : e (1 : Fin 2) ≤ q)
    (hsum : q ≤ e (0 : Fin 2) + e (1 : Fin 2)) :
    (formalLogOnePlusProductArgumentBasicFactorChoices q e).card =
      Nat.choose q (e (0 : Fin 2) + e (1 : Fin 2) - q) *
        Nat.choose
          (q - (e (0 : Fin 2) + e (1 : Fin 2) - q))
          (q - e (1 : Fin 2)) := by
  have hEq :
      formalLogOnePlusProductArgumentBasicFactorChoices q e =
        formalLogOnePlusProductArgumentBasicFactorLabelCountChoices q e := by
    apply Finset.Subset.antisymm
    · exact
        formalLogOnePlusProductArgumentBasicFactorChoices_subset_labelCountChoices
          q e
    · exact
        formalLogOnePlusProductArgumentBasicFactorLabelCountChoices_subset_choices
          hleft hright hsum
  rw [hEq]
  rw [formalLogOnePlusProductArgumentBasicFactorLabelCountChoices_card_eq_mixedLeftChoices_card
    hleft hright hsum]
  rw [formalLogOnePlusProductArgumentMixedLeftChoices_card]

theorem formalLogOnePlusProductArgument_choiceCounts_left_coord_le_q
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    e (0 : Fin 2) ≤ q := by
  rcases formalLogOnePlusProductArgument_choiceCounts_system
      hl hbasic with ⟨hleft, _hright, htotal⟩
  have hq :
      q =
        e (0 : Fin 2) +
          formalLogOnePlusProductArgumentRightChoiceCount q l := by
    calc
      q =
        formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l := htotal.symm
      _ =
        (formalLogOnePlusProductArgumentLeftChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
            formalLogOnePlusProductArgumentRightChoiceCount q l := by
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ =
        e (0 : Fin 2) +
          formalLogOnePlusProductArgumentRightChoiceCount q l := by
        rw [hleft]
  exact Nat.le.intro hq.symm

theorem formalLogOnePlusProductArgument_choiceCounts_right_coord_le_q
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    e (1 : Fin 2) ≤ q := by
  rcases formalLogOnePlusProductArgument_choiceCounts_system
      hl hbasic with ⟨_hleft, hright, htotal⟩
  have hq :
      q =
        e (1 : Fin 2) +
          formalLogOnePlusProductArgumentLeftChoiceCount q l := by
    calc
      q =
        formalLogOnePlusProductArgumentLeftChoiceCount q l +
            formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l := htotal.symm
      _ =
        (formalLogOnePlusProductArgumentRightChoiceCount q l +
          formalLogOnePlusProductArgumentMixedChoiceCount q l) +
            formalLogOnePlusProductArgumentLeftChoiceCount q l := by
        simp only [Nat.add_left_comm, Nat.add_comm]
      _ =
        e (1 : Fin 2) +
          formalLogOnePlusProductArgumentLeftChoiceCount q l := by
        rw [hright]
  exact Nat.le.intro hq.symm

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PadicLinearOfContinuous
section
noncomputable section

namespace LocalFieldTheory.DiscreteValuationField

noncomputable def continuousAddEquivOfMultiplicativeSource
    {C G : Type*} [AddZeroClass C] [MulOneClass G]
    [TopologicalSpace C] [TopologicalSpace G]
    (e : Multiplicative C ≃ₜ* G) : Additive G ≃ₜ+ C :=
  { (MulEquiv.toAdditiveRight e.toMulEquiv).symm with
    continuous_toFun := e.continuous_invFun
    continuous_invFun := e.continuous_toFun }

noncomputable def continuousMulEquivOfAdditiveTarget
    {C G : Type*} [AddZeroClass C] [MulOneClass G]
    [TopologicalSpace C] [TopologicalSpace G]
    (e : C ≃ₜ+ Additive G) : Multiplicative C ≃ₜ* G :=
  { e.toAddEquiv.toMultiplicativeLeft with
    continuous_toFun := e.continuous_toFun
    continuous_invFun := e.continuous_invFun }

variable {p : ℕ} [Fact p.Prime]
variable {A B : Type*}
variable [TopologicalSpace A] [TopologicalSpace B]
variable [AddCommMonoid A] [AddCommMonoid B]
variable [Module ℤ_[p] A] [Module ℤ_[p] B]
variable [ContinuousSMul ℤ_[p] A] [ContinuousSMul ℤ_[p] B]
variable [T2Space B]

theorem map_padicInt_smul_of_continuous
    (f : A →+ B) (hf : Continuous f) (a : ℤ_[p]) (x : A) :
    f (a • x) = a • f x := by
  have hleft : Continuous (fun z : ℤ_[p] => f (z • x)) :=
    hf.comp (continuous_id.smul continuous_const)
  have hright : Continuous (fun z : ℤ_[p] => z • f x) :=
    continuous_id.smul continuous_const
  have hclosed : IsClosed {z : ℤ_[p] | f (z • x) = z • f x} :=
    isClosed_eq hleft hright
  refine PadicInt.denseRange_natCast.induction_on a hclosed ?_
  intro n
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul]

noncomputable def padicLinearEquivOfContinuousAddEquiv
    (e : A ≃+ B) (he : Continuous e) : A ≃ₗ[ℤ_[p]] B :=
  { e with
    map_smul' := fun a x =>
      map_padicInt_smul_of_continuous e.toAddMonoidHom he a x }

theorem continuous_padicInt_finPi_linearMap
    {M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [Module ℤ_[p] M] [ContinuousAdd M] [ContinuousSMul ℤ_[p] M]
    (d : ℕ) (f : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] M) : Continuous f := by
  classical
  have hfun :
      (fun x : Fin d → ℤ_[p] => f x) =
        fun x => ∑ i : Fin d,
          x i • f (Pi.single (M := fun _ : Fin d => ℤ_[p]) i 1) := by
    funext x
    have hx : x = ∑ i : Fin d,
        x i • Pi.single (M := fun _ : Fin d => ℤ_[p]) i 1 :=
      pi_eq_sum_univ' x
    calc
      f x = f (∑ i : Fin d,
          x i • Pi.single (M := fun _ : Fin d => ℤ_[p]) i 1) :=
        congrArg f hx
      _ = ∑ i : Fin d,
          x i • f (Pi.single (M := fun _ : Fin d => ℤ_[p]) i 1) := by
        simp only [map_sum, map_smul]
  change Continuous (fun x : Fin d → ℤ_[p] => f x)
  rw [hfun]
  fun_prop

theorem moduleFinite_of_surjective_of_ker
    {R M N : Type*} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f)
    [Module.Finite R N] [Module.Finite R (LinearMap.ker f)] :
    Module.Finite R M := by
  let e : (M ⧸ LinearMap.ker f) ≃ₗ[R] N :=
    f.quotKerEquivOfSurjective hf
  let : Module.Finite R (M ⧸ LinearMap.ker f) :=
    Module.Finite.equiv e.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

end LocalFieldTheory.DiscreteValuationField
end
end

