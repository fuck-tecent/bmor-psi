import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.AlgIndep
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Chow Forms of Homogeneous Prime Ideals in `R₀[X₀, X₁, X₂, X₃]`

Over a characteristic-zero PID `R₀` (used for both `R₀ = ℤ` and `R₀ = Polynomial ℂ`), we define
admissible homogeneous prime ideals `𝔭 ⊂ R₀[X₀, X₁, X₂, X₃]` (with `𝔭 ∩ R₀ = ⊥` and `X₀ ∉ 𝔭`),
their affine coordinate ring and function field `FuncField 𝔭`, their projective dimension `m ∈ {0, 1, 2}`
(transcendence degree over `FractionRing R₀`), and construct the unique (up to `R₀ˣ`) irreducible
Chow form `F_𝔭 ∈ R₀[u^{(0)}, ..., u^{(m)}]` generating `ker phiChow`.
-/

namespace Nesterenko1996.ChowForm

universe u

open MvPolynomial

section DehomogAndAdmissible

variable {R₀ : Type*} [CommRing R₀]

/-- Dehomogenization `R₀[X₀, X₁, X₂, X₃] →ₐ[R₀] R₀[x₁, x₂, x₃]` setting `X₀ = 1`. -/
noncomputable def dehomogR (R₀ : Type*) [CommRing R₀] :
    MvPolynomial (Fin 4) R₀ →ₐ[R₀] MvPolynomial (Fin 3) R₀ :=
  MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin 3) R₀) MvPolynomial.X)

@[simp] lemma dehomogR_X0 : dehomogR R₀ (MvPolynomial.X 0) = 1 := by
  simp [dehomogR]

@[simp] lemma dehomogR_X_succ (i : Fin 3) :
    dehomogR R₀ (MvPolynomial.X i.succ) = MvPolynomial.X i := by
  simp [dehomogR]

/-- A homogeneous polynomial in `R₀[X₀, X₁, X₂, X₃]` whose dehomogenization vanishes is zero. -/
lemma eq_zero_of_isHomogeneous_of_dehomogR_eq_zero {d : ℕ}
    {F : MvPolynomial (Fin 4) R₀} (hF : F.IsHomogeneous d)
    (h0 : dehomogR R₀ F = 0) : F = 0 := by
  classical
  ext e
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hdeg : ∑ i : Fin 4, e i = d
  · -- Extract the `(fun i : Fin 3 => e i.succ)` coefficient of `dehomogR R₀ F = 0`
    let e' : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => e i.succ)
    have hcoeff := congr_arg (MvPolynomial.lcoeff R₀ e') h0
    rw [map_zero, F.as_sum, map_sum, map_sum] at hcoeff
    simp only [MvPolynomial.lcoeff_apply] at hcoeff
    have hterm : ∀ u ∈ F.support,
        (dehomogR R₀ (MvPolynomial.monomial u (F.coeff u))).coeff e' =
          if u = e then F.coeff u else 0 := by
      intro u hu
      have hud : ∑ i : Fin 4, u i = d := by
        have h1 := hF (Finsupp.mem_support_iff.mp hu)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
      let u' : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin 3 => u i.succ)
      have hdehom_mon : dehomogR R₀ (MvPolynomial.monomial u (F.coeff u)) =
          MvPolynomial.monomial u' (F.coeff u) := by
        rw [MvPolynomial.monomial_eq, map_mul, dehomogR, MvPolynomial.aeval_C,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp), map_prod]
        rw [Fin.prod_univ_succ]
        simp only [map_pow, MvPolynomial.aeval_X, Fin.cases_zero, one_pow, one_mul, Fin.cases_succ]
        rw [MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq,
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
        rfl
      rw [hdehom_mon, MvPolynomial.coeff_monomial]
      have hiff : u' = e' ↔ u = e := by
        constructor
        · intro h
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · have hs_u : u 0 + ∑ j : Fin 3, u j.succ = d := by
              rw [← Fin.sum_univ_succ]; exact hud
            have hs_e : e 0 + ∑ j : Fin 3, e j.succ = d := by
              rw [← Fin.sum_univ_succ]; exact hdeg
            have hj : ∀ j : Fin 3, u j.succ = e j.succ := fun j => by
              have := DFunLike.congr_fun h j
              exact this
            simp only [hj] at hs_u
            omega
          · exact DFunLike.congr_fun h j
        · rintro rfl; rfl
      by_cases h : u = e
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    have hsum_eq : ∑ u ∈ F.support,
        (dehomogR R₀ (MvPolynomial.monomial u (F.coeff u))).coeff e' = F.coeff e := by
      rw [Finset.sum_congr rfl hterm]
      by_cases he : e ∈ F.support
      · rw [Finset.sum_ite_eq' F.support e]; simp [he]
      · rw [Finset.sum_ite_eq' F.support e]; simp [he, Finsupp.notMem_support_iff.mp he]
    rw [hsum_eq] at hcoeff
    exact hcoeff
  · by_contra hc
    have := hF hc
    exact hdeg (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this)

/-- An ideal `𝔭 ⊂ R₀[X₀, X₁, X₂, X₃]` is homogeneous if it contains all homogeneous components
of its elements. -/
def IsHomogIdeal (𝔭 : Ideal (MvPolynomial (Fin 4) R₀)) : Prop :=
  ∀ F ∈ 𝔭, ∀ d : ℕ, MvPolynomial.homogeneousComponent d F ∈ 𝔭

/-- An admissible homogeneous prime ideal `𝔭 ⊂ R₀[X₀, X₁, X₂, X₃]`: prime, homogeneous,
disjoint from `R₀ \ {0}`, and not containing `X₀`. -/
structure AdmissiblePrime (𝔭 : Ideal (MvPolynomial (Fin 4) R₀)) : Prop where
  isPrime : 𝔭.IsPrime
  isHomog : IsHomogIdeal 𝔭
  comap_C : ∀ c : R₀, MvPolynomial.C c ∈ 𝔭 → c = 0
  X0_not_mem : MvPolynomial.X 0 ∉ 𝔭

/-- The affine ideal `𝔭_aff ⊂ R₀[x₁, x₂, x₃]` obtained by setting `X₀ = 1`. -/
noncomputable def affPrime (𝔭 : Ideal (MvPolynomial (Fin 4) R₀)) :
    Ideal (MvPolynomial (Fin 3) R₀) :=
  𝔭.map (dehomogR R₀ : MvPolynomial (Fin 4) R₀ →+* MvPolynomial (Fin 3) R₀)

lemma dehomogR_surjective : Function.Surjective (dehomogR R₀) := by
  intro g
  refine ⟨MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.X i.succ) g, ?_⟩
  have hcomp : (dehomogR R₀).comp
      (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.X i.succ)) = AlgHom.id R₀ _ := by
    ext i; simp [dehomogR]
  exact AlgHom.congr_fun hcomp g

lemma mem_affPrime_iff_exists_preimage (𝔭 : Ideal (MvPolynomial (Fin 4) R₀))
    (g : MvPolynomial (Fin 3) R₀) :
    g ∈ affPrime 𝔭 ↔ ∃ F ∈ 𝔭, dehomogR R₀ F = g := by
  constructor
  · intro hg
    refine Submodule.span_induction ?_ ⟨0, 𝔭.zero_mem, map_zero _⟩ ?_ ?_ hg
    · rintro _ ⟨F, hF, rfl⟩; exact ⟨F, hF, rfl⟩
    · rintro _ _ _ _ ⟨F₁, hF₁, rfl⟩ ⟨F₂, hF₂, rfl⟩
      exact ⟨F₁ + F₂, 𝔭.add_mem hF₁ hF₂, map_add _ _ _⟩
    · rintro a _ _ ⟨F, hF, rfl⟩
      obtain ⟨A, rfl⟩ := dehomogR_surjective a
      exact ⟨A * F, 𝔭.mul_mem_left A hF, map_mul _ _ _⟩
  · rintro ⟨F, hF, rfl⟩
    exact Ideal.mem_map_of_mem _ hF

/-- For a homogeneous polynomial `G`, `dehomogR R₀ G ∈ affPrime 𝔭 ↔ G ∈ 𝔭`. -/
lemma mem_affPrime_iff_of_isHomogeneous {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {d : ℕ} {G : MvPolynomial (Fin 4) R₀}
    (hGd : G.IsHomogeneous d) :
    dehomogR R₀ G ∈ affPrime 𝔭 ↔ G ∈ 𝔭 := by
  constructor
  · intro hmem
    obtain ⟨F, hF, hFG⟩ := (mem_affPrime_iff_exists_preimage 𝔭 _).mp hmem
    set M := max d F.totalDegree
    let Fhom : MvPolynomial (Fin 4) R₀ :=
      ∑ j ∈ Finset.range (F.totalDegree + 1),
        MvPolynomial.X 0 ^ (M - j) * MvPolynomial.homogeneousComponent j F
    have hFhom_mem : Fhom ∈ 𝔭 :=
      𝔭.sum_mem fun j _ => 𝔭.mul_mem_left _ (h𝔭.isHomog F hF j)
    have hFhom_hom : Fhom.IsHomogeneous M := by
      refine (MvPolynomial.homogeneousSubmodule (Fin 4) R₀ M).sum_mem fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1 : (MvPolynomial.X (R := R₀) (0 : Fin 4) ^ (M - j)).IsHomogeneous (M - j) := by
        simpa using (MvPolynomial.isHomogeneous_X R₀ (0 : Fin 4)).pow (M - j)
      have hmul := h1.mul (MvPolynomial.homogeneousComponent_isHomogeneous j F)
      have hsum : M - j + j = M := Nat.sub_add_cancel (by omega)
      rwa [hsum] at hmul
    have hFhom_dehom : dehomogR R₀ Fhom = dehomogR R₀ F := by
      dsimp only [Fhom]
      rw [map_sum]
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent F, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, dehomogR_X0, one_pow, one_mul]
    have hXG_hom : (MvPolynomial.X 0 ^ (M - d) * G).IsHomogeneous M := by
      have h1 : (MvPolynomial.X (R := R₀) (0 : Fin 4) ^ (M - d)).IsHomogeneous (M - d) := by
        simpa using (MvPolynomial.isHomogeneous_X R₀ (0 : Fin 4)).pow (M - d)
      have hmul := h1.mul hGd
      have hsum : M - d + d = M := Nat.sub_add_cancel (le_max_left d F.totalDegree)
      rwa [hsum] at hmul
    have hdiff0 : MvPolynomial.X 0 ^ (M - d) * G - Fhom = 0 :=
      eq_zero_of_isHomogeneous_of_dehomogR_eq_zero (hXG_hom.sub hFhom_hom) (by
        rw [map_sub, map_mul, map_pow, dehomogR_X0, one_pow, one_mul, hFhom_dehom, hFG, sub_self])
    have hXG_mem : MvPolynomial.X 0 ^ (M - d) * G ∈ 𝔭 := by
      rw [sub_eq_zero.mp hdiff0]; exact hFhom_mem
    rcases h𝔭.isPrime.mem_or_mem hXG_mem with hpow | hGm
    · exact (h𝔭.X0_not_mem (h𝔭.isPrime.mem_of_pow_mem _ hpow)).elim
    · exact hGm
  · intro hG
    exact Ideal.mem_map_of_mem _ hG

lemma affPrime_isPrime {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) : (affPrime 𝔭).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : MvPolynomial (Fin 3) R₀) ∈ affPrime 𝔭 := by rw [htop]; exact Submodule.mem_top
    have h1' : dehomogR R₀ (1 : MvPolynomial (Fin 4) R₀) ∈ affPrime 𝔭 := by simpa using h1
    have h1_mem : (1 : MvPolynomial (Fin 4) R₀) ∈ 𝔭 :=
      (mem_affPrime_iff_of_isHomogeneous h𝔭 (MvPolynomial.isHomogeneous_one (Fin 4) R₀)).mp h1'
    exact h𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1_mem isUnit_one)
  · intro a b hab
    -- Homogenize `a` and `b` to degrees `da, db`
    let homOf (g : MvPolynomial (Fin 3) R₀) : MvPolynomial (Fin 4) R₀ :=
      let F : MvPolynomial (Fin 4) R₀ :=
        MvPolynomial.aeval (fun i : Fin 3 => (MvPolynomial.X i.succ : MvPolynomial (Fin 4) R₀)) g
      ∑ j ∈ Finset.range (F.totalDegree + 1),
        MvPolynomial.X 0 ^ (F.totalDegree - j) * MvPolynomial.homogeneousComponent j F
    have hhom_deg : ∀ g : MvPolynomial (Fin 3) R₀,
        (homOf g).IsHomogeneous
          (MvPolynomial.aeval (fun i : Fin 3 => (MvPolynomial.X i.succ : MvPolynomial (Fin 4) R₀)) g).totalDegree := by
      intro g
      dsimp only [homOf]
      refine (MvPolynomial.homogeneousSubmodule (Fin 4) R₀ _).sum_mem fun j hj => ?_
      rw [Finset.mem_range] at hj
      set F : MvPolynomial (Fin 4) R₀ :=
        MvPolynomial.aeval (fun i : Fin 3 => (MvPolynomial.X i.succ : MvPolynomial (Fin 4) R₀)) g
      have h1 : (MvPolynomial.X (R := R₀) (0 : Fin 4) ^ (F.totalDegree - j)).IsHomogeneous
          (F.totalDegree - j) := by
        simpa using (MvPolynomial.isHomogeneous_X R₀ (0 : Fin 4)).pow (F.totalDegree - j)
      have hmul := h1.mul (MvPolynomial.homogeneousComponent_isHomogeneous j F)
      have hsum : F.totalDegree - j + j = F.totalDegree := Nat.sub_add_cancel (by omega)
      rwa [hsum] at hmul
    have hhom_dehom : ∀ g : MvPolynomial (Fin 3) R₀, dehomogR R₀ (homOf g) = g := by
      intro g
      set F : MvPolynomial (Fin 4) R₀ :=
        MvPolynomial.aeval (fun i : Fin 3 => (MvPolynomial.X i.succ : MvPolynomial (Fin 4) R₀)) g
      have h1 : dehomogR R₀ (homOf g) = dehomogR R₀ F := by
        dsimp only [homOf]
        rw [map_sum]
        conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent F, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, dehomogR_X0, one_pow, one_mul]
      rw [h1]
      have hcomp : (dehomogR R₀).comp
          (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.X i.succ)) = AlgHom.id R₀ _ := by
        ext i; simp [dehomogR]
      exact AlgHom.congr_fun hcomp g
    have hab' : dehomogR R₀ (homOf a * homOf b) ∈ affPrime 𝔭 := by
      rw [map_mul, hhom_dehom, hhom_dehom]; exact hab
    have hmul_mem : homOf a * homOf b ∈ 𝔭 :=
      (mem_affPrime_iff_of_isHomogeneous h𝔭 ((hhom_deg a).mul (hhom_deg b))).mp hab'
    rcases h𝔭.isPrime.mem_or_mem hmul_mem with ha | hb
    · left; rw [← hhom_dehom a]; exact Ideal.mem_map_of_mem _ ha
    · right; rw [← hhom_dehom b]; exact Ideal.mem_map_of_mem _ hb

lemma affPrime_comap_C {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) (c : R₀) (hc : MvPolynomial.C c ∈ affPrime 𝔭) : c = 0 := by
  have hc' : dehomogR R₀ (MvPolynomial.C c) ∈ affPrime 𝔭 := by
    simpa [dehomogR] using hc
  exact h𝔭.comap_C c ((mem_affPrime_iff_of_isHomogeneous h𝔭
    (MvPolynomial.isHomogeneous_C (Fin 4) c)).mp hc')

end DehomogAndAdmissible

section ChowFormExistence

variable {R₀ : Type u} [CommRing R₀] [IsDomain R₀]

/-- The affine coordinate ring `R₀[x₁, x₂, x₃] ⧸ affPrime 𝔭`. -/
abbrev CoordRing (𝔭 : Ideal (MvPolynomial (Fin 4) R₀)) :=
  MvPolynomial (Fin 3) R₀ ⧸ affPrime 𝔭

/-- The function field `Frac(R₀[x₁, x₂, x₃] ⧸ affPrime 𝔭)`. -/
abbrev FuncField (𝔭 : Ideal (MvPolynomial (Fin 4) R₀)) :=
  FractionRing (CoordRing 𝔭)

omit [IsDomain R₀] in
lemma coordRing_isDomain {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) : IsDomain (CoordRing 𝔭) := by
  have := affPrime_isPrime h𝔭
  exact Ideal.Quotient.isDomain (affPrime 𝔭)

omit [IsDomain R₀] in
lemma algebraMap_R₀_coordRing_injective {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) :
    Function.Injective (algebraMap R₀ (CoordRing 𝔭)) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  change Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.C c) = 0 at hc
  exact affPrime_comap_C h𝔭 c (Ideal.Quotient.eq_zero_iff_mem.mp hc)

/-- The canonical embedding `FractionRing R₀ →+* FuncField 𝔭`. -/
noncomputable def baseFieldMap {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) : FractionRing R₀ →+* FuncField 𝔭 := by
  haveI : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  refine IsLocalization.lift (M := nonZeroDivisors R₀)
    (g := (algebraMap (CoordRing 𝔭) (FuncField 𝔭)).comp (algebraMap R₀ (CoordRing 𝔭))) ?_
  intro y
  have hy0 : (y : R₀) ≠ 0 := nonZeroDivisors.ne_zero y.2
  have h1 : algebraMap R₀ (CoordRing 𝔭) y ≠ 0 := fun h =>
    hy0 (algebraMap_R₀_coordRing_injective h𝔭 (by simpa using h))
  have h2 : algebraMap (CoordRing 𝔭) (FuncField 𝔭) (algebraMap R₀ (CoordRing 𝔭) y) ≠ 0 := fun h =>
    h1 (IsFractionRing.injective (CoordRing 𝔭) (FuncField 𝔭) (by simpa using h))
  exact isUnit_iff_ne_zero.mpr h2

/-- The affine coordinates `ξ₁, ξ₂, ξ₃ ∈ FuncField 𝔭`. -/
noncomputable def xiAff (𝔭 : Ideal (MvPolynomial (Fin 4) R₀)) (i : Fin 3) : FuncField 𝔭 :=
  algebraMap (CoordRing 𝔭) (FuncField 𝔭) (Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.X i))

/-- The projective coordinates `(1, ξ₁, ξ₂, ξ₃) : Fin 4 → FuncField 𝔭`. -/
noncomputable def xiProj (𝔭 : Ideal (MvPolynomial (Fin 4) R₀)) : Fin 4 → FuncField 𝔭 :=
  Fin.cases 1 (xiAff 𝔭)

omit [IsDomain R₀] in
lemma eval₂_xiProj_eq_zero_iff {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) {d : ℕ} {H : MvPolynomial (Fin 4) R₀}
    (hHd : H.IsHomogeneous d) :
    MvPolynomial.eval₂ (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) H = 0 ↔ H ∈ 𝔭 := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  have hcomp : MvPolynomial.eval₂ (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) H =
      algebraMap (CoordRing 𝔭) (FuncField 𝔭)
        (Ideal.Quotient.mk (affPrime 𝔭) (dehomogR R₀ H)) := by
    have h1 : (algebraMap (CoordRing 𝔭) (FuncField 𝔭)).comp
        ((Ideal.Quotient.mk (affPrime 𝔭)).comp (dehomogR R₀ : _ →+* _)) =
        MvPolynomial.eval₂Hom (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.coe_coe, MvPolynomial.eval₂Hom_C, dehomogR,
          MvPolynomial.aeval_C]
        rw [IsScalarTower.algebraMap_apply R₀ (CoordRing 𝔭) (FuncField 𝔭)]
        rfl
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [xiProj]
        · simp [xiProj, xiAff]
    exact (RingHom.congr_fun h1 H).symm
  rw [hcomp]
  constructor
  · intro h0
    have hq0 : Ideal.Quotient.mk (affPrime 𝔭) (dehomogR R₀ H) = 0 :=
      IsFractionRing.injective (CoordRing 𝔭) (FuncField 𝔭) (by rw [h0, map_zero])
    exact (mem_affPrime_iff_of_isHomogeneous h𝔭 hHd).mp (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  · intro hH
    have hmem : dehomogR R₀ H ∈ affPrime 𝔭 :=
      (mem_affPrime_iff_of_isHomogeneous h𝔭 hHd).mpr hH
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]

/-- `𝔭` has projective dimension `m` if some `m`-element subset of `{ξ₁, ξ₂, ξ₃}` is a
transcendence basis of `FuncField 𝔭` over `FractionRing R₀`. -/
def HasDim {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭) (m : ℕ) : Prop :=
  letI : Algebra (FractionRing R₀) (FuncField 𝔭) := (baseFieldMap h𝔭).toAlgebra
  ∃ f : Fin m ↪ Fin 3, IsTranscendenceBasis (FractionRing R₀) (xiAff 𝔭 ∘ f)

/-- Every admissible prime has some dimension `m ≤ 3`. -/
lemma exists_hasDim {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭) :
    ∃ m ≤ 3, HasDim h𝔭 m := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (FractionRing R₀) (FuncField 𝔭) := (baseFieldMap h𝔭).toAlgebra
  -- `FuncField 𝔭` is algebraic (in fact generated as a field) over `K₀[ξ₁, ξ₂, ξ₃]`
  set K₀ := FractionRing R₀
  set A := Algebra.adjoin K₀ (Set.range (xiAff 𝔭))
  have hA_alg : Algebra.IsAlgebraic A (FuncField 𝔭) := by
    have hmem_coord : ∀ g : MvPolynomial (Fin 3) R₀,
        algebraMap (CoordRing 𝔭) (FuncField 𝔭) (Ideal.Quotient.mk (affPrime 𝔭) g) ∈ A := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C c =>
        have hEq : algebraMap (CoordRing 𝔭) (FuncField 𝔭)
            (Ideal.Quotient.mk (affPrime 𝔭) (MvPolynomial.C c)) =
            algebraMap K₀ (FuncField 𝔭) (algebraMap R₀ K₀ c) := by
          change _ = baseFieldMap h𝔭 (algebraMap R₀ K₀ c)
          rw [baseFieldMap, IsLocalization.lift_eq]
          rfl
        rw [hEq]
        exact Subalgebra.algebraMap_mem A _
      | add g₁ g₂ ih₁ ih₂ =>
        rw [map_add, map_add]; exact Subalgebra.add_mem A ih₁ ih₂
      | mul_X g i ih =>
        rw [map_mul, map_mul]
        exact Subalgebra.mul_mem A ih (Algebra.subset_adjoin ⟨i, rfl⟩)
    constructor
    intro z
    obtain ⟨⟨num, den⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (CoordRing 𝔭)) z
    dsimp only at hz
    obtain ⟨g_num, rfl⟩ := Ideal.Quotient.mk_surjective num
    obtain ⟨g_den, hg_den⟩ := Ideal.Quotient.mk_surjective (den : CoordRing 𝔭)
    have hnum_mem : algebraMap (CoordRing 𝔭) (FuncField 𝔭)
        (Ideal.Quotient.mk (affPrime 𝔭) g_num) ∈ A := hmem_coord g_num
    have hden_mem : algebraMap (CoordRing 𝔭) (FuncField 𝔭) (den : CoordRing 𝔭) ∈ A := by
      rw [← hg_den]; exact hmem_coord g_den
    have hden0 : (⟨_, hden_mem⟩ : A) ≠ 0 := by
      intro h0
      have hv : algebraMap (CoordRing 𝔭) (FuncField 𝔭) (den : CoordRing 𝔭) = 0 :=
        congr_arg Subtype.val h0
      have hd0 : (den : CoordRing 𝔭) = 0 :=
        IsFractionRing.injective _ _ (by rw [hv, map_zero])
      exact nonZeroDivisors.ne_zero den.2 hd0
    -- `z = num / den` satisfies the linear polynomial `den * X - num` over `A`!
    refine ⟨Polynomial.C ⟨_, hden_mem⟩ * Polynomial.X - Polynomial.C ⟨_, hnum_mem⟩, ?_, ?_⟩
    · intro h0
      have := congr_arg (fun p : Polynomial A => p.coeff 1) h0
      simp [hden0] at this
    · rw [← hz, IsFractionRing.mk'_eq_div]
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      have hden_ne : algebraMap (CoordRing 𝔭) (FuncField 𝔭) (den : CoordRing 𝔭) ≠ 0 := fun h =>
        hden0 (Subtype.ext h)
      change algebraMap (CoordRing 𝔭) (FuncField 𝔭) (den : CoordRing 𝔭) *
        (algebraMap (CoordRing 𝔭) (FuncField 𝔭) (Ideal.Quotient.mk (affPrime 𝔭) g_num) /
         algebraMap (CoordRing 𝔭) (FuncField 𝔭) (den : CoordRing 𝔭)) -
        algebraMap (CoordRing 𝔭) (FuncField 𝔭) (Ideal.Quotient.mk (affPrime 𝔭) g_num) = 0
      rw [mul_div_cancel₀ _ hden_ne, sub_self]
  -- Extract a transcendence basis `s ⊆ Set.range (xiAff 𝔭)`
  obtain ⟨s, hs_sub, hs_tb⟩ :=
    exists_isTranscendenceBasis_subset (R := K₀) (Set.range (xiAff 𝔭))
  -- Pull `s` back to a subset `I : Finset (Fin 3)` of indices
  have hs_fin : s.Finite := (Set.finite_range (xiAff 𝔭)).subset hs_sub
  let pick : s → Fin 3 := fun x => Classical.choose (hs_sub x.2)
  have hpick_spec : ∀ x : s, xiAff 𝔭 (pick x) = x.1 := fun x => Classical.choose_spec (hs_sub x.2)
  have hpick_inj : Function.Injective pick := by
    intro x₁ x₂ h
    exact Subtype.ext (by rw [← hpick_spec x₁, ← hpick_spec x₂, h])
  let _ : Fintype s := hs_fin.fintype
  let eFin : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let m := Fintype.card s
  have hm_le : m ≤ 3 := by
    have := Fintype.card_le_of_injective pick hpick_inj
    simpa [m] using this
  let f : Fin m ↪ Fin 3 := ⟨fun j => pick (eFin.symm j), hpick_inj.comp eFin.symm.injective⟩
  refine ⟨m, hm_le, f, ?_⟩
  have hcomp : xiAff 𝔭 ∘ f = (Subtype.val : s → FuncField 𝔭) ∘ eFin.symm := by
    ext j; exact hpick_spec (eFin.symm j)
  rw [hcomp]
  exact hs_tb.comp_equiv eFin.symm

lemma hasDim_unique {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m₁ m₂ : ℕ} (h₁ : HasDim h𝔭 m₁) (h₂ : HasDim h𝔭 m₂) : m₁ = m₂ := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (FractionRing R₀) (FuncField 𝔭) := (baseFieldMap h𝔭).toAlgebra
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  have hcard := hf₁.lift_cardinalMk_eq hf₂
  simpa using hcard

lemma hasDim_lt_three_of_ne_bot {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)}
    (h𝔭 : AdmissiblePrime 𝔭) (hne : 𝔭 ≠ ⊥) {m : ℕ} (hdim : HasDim h𝔭 m) : m < 3 := by
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (FractionRing R₀) (FuncField 𝔭) := (baseFieldMap h𝔭).toAlgebra
  have : IsScalarTower R₀ (FractionRing R₀) (FuncField 𝔭) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext c
      change algebraMap R₀ (FuncField 𝔭) c = baseFieldMap h𝔭 (algebraMap R₀ (FractionRing R₀) c)
      rw [baseFieldMap, IsLocalization.lift_eq]
      rfl)
  obtain ⟨f, hf⟩ := hdim
  have hm_le : m ≤ 3 := by
    have := Fintype.card_le_of_injective f f.injective
    simpa using this
  rcases eq_or_lt_of_le hm_le with rfl | hlt
  · exfalso
    -- `f : Fin 3 ↪ Fin 3` is bijective, so `xiAff 𝔭` is algebraically independent over `K₀`
    have hf_bij : Function.Bijective f := (Finite.injective_iff_bijective).mp f.injective
    let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective f hf_bij
    have hind : AlgebraicIndependent (FractionRing R₀) (xiAff 𝔭) := by
      have h1 := hf.1.comp e.symm e.symm.injective
      convert h1 using 1
      ext i
      exact congr_arg (xiAff 𝔭) (e.apply_symm_apply i).symm
    -- Every nonzero homogeneous element `H ∈ 𝔭` gives a nonzero relation on `xiAff 𝔭`, contradiction!
    have hzero : 𝔭 = ⊥ := by
      rw [eq_bot_iff]
      intro F hF
      rw [Ideal.mem_bot, ← MvPolynomial.sum_homogeneousComponent F]
      refine Finset.sum_eq_zero fun d _ => ?_
      set H := MvPolynomial.homogeneousComponent d F
      have hH_mem : H ∈ 𝔭 := h𝔭.isHomog F hF d
      have hH_hom : H.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d F
      have heval : MvPolynomial.eval₂ (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) H = 0 :=
        (eval₂_xiProj_eq_zero_iff h𝔭 hH_hom).mpr hH_mem
      have hdehom_eval : MvPolynomial.aeval (xiAff 𝔭)
          ((dehomogR R₀ H).map (algebraMap R₀ (FractionRing R₀))) = 0 := by
        rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_def]
        have h2 : (MvPolynomial.eval₂Hom (algebraMap R₀ (FuncField 𝔭)) (xiAff 𝔭)).comp
            (dehomogR R₀ : _ →+* _) =
            MvPolynomial.eval₂Hom (algebraMap R₀ (FuncField 𝔭)) (xiProj 𝔭) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [dehomogR]
          · intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [xiProj]
        have hcompat := RingHom.congr_fun h2 H
        exact hcompat.trans heval
      have hmap0 : (dehomogR R₀ H).map (algebraMap R₀ (FractionRing R₀)) = 0 :=
        (algebraicIndependent_iff.mp hind) _ hdehom_eval
      have hdehom0 : dehomogR R₀ H = 0 :=
        MvPolynomial.map_injective _ (IsFractionRing.injective R₀ (FractionRing R₀))
          (by rw [hmap0, map_zero])
      exact eq_zero_of_isHomogeneous_of_dehomogR_eq_zero hH_hom hdehom0
    exact hne hzero
  · exact hlt

/-- The generic-hyperplane ring homomorphism
`phiChow : R₀[u^{(0)}, ..., u^{(m)}] →ₐ[R₀] (FuncField 𝔭)[u_{j, i}]`
sending `u_{j, 0} ↦ -∑_{i=1}^3 u_{j, i} ξ_i` and `u_{j, i} ↦ u_{j, i}`. -/
noncomputable def phiChow (𝔭 : Ideal (MvPolynomial (Fin 4) R₀)) (m : ℕ) :
    MvPolynomial (Fin (m + 1) × Fin 4) R₀ →ₐ[R₀]
      MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔭) :=
  MvPolynomial.aeval fun p : Fin (m + 1) × Fin 4 =>
    Fin.cases (linForm (FuncField 𝔭) (xiAff 𝔭) (m + 1) p.1)
      (fun i : Fin 3 => MvPolynomial.X (p.1, i)) p.2

/-- Variable equivalence splitting `Fin (m + 1) × Fin 4` into `Option (baseVar m)` where `none`
is the distinguished variable `(Fin.last m, 0)`. -/
def varSplitEquiv (m : ℕ) : Option (baseVar m) ≃ Fin (m + 1) × Fin 4 where
  toFun
    | none => (Fin.last m, 0)
    | some (Sum.inl (j, i)) => (j, i.succ)
    | some (Sum.inr j) => (j.castSucc, 0)
  invFun p :=
    Fin.cases
      (Fin.lastCases none (fun j => some (Sum.inr j)) p.1)
      (fun i => some (Sum.inl (p.1, i)))
      p.2
  left_inv o := by
    rcases o with _ | (⟨j, i⟩ | j)
    · simp
    · simp
    · simp
  right_inv p := by
    rcases p with ⟨j, k⟩
    refine Fin.cases ?_ (fun i => by simp) k
    refine Fin.lastCases (by simp) (fun j' => by simp) j

/-- Algebra equivalence `R₀[u^{(0)}, ..., u^{(m)}] ≃ₐ[R₀] (R₀[baseVar m])[T]` where `T = u_{m, 0}`. -/
noncomputable def splitPolyEquiv (R₀ : Type u) [CommRing R₀] (m : ℕ) :
    MvPolynomial (Fin (m + 1) × Fin 4) R₀ ≃ₐ[R₀] Polynomial (MvPolynomial (baseVar m) R₀) :=
  (MvPolynomial.renameEquiv R₀ (varSplitEquiv m).symm).trans
    (MvPolynomial.optionEquivLeft R₀ (baseVar m))

/-- Over a UFD `B`, every irreducible polynomial `p ∈ (FractionRing B)[X]` lifts to a primitive
irreducible polynomial `q ∈ B[X]` whose image in `(FractionRing B)[X]` is a nonzero scalar
multiple of `p`. -/
lemma exists_primitive_of_irreducible_fraction {B : Type u} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] {p : Polynomial (FractionRing B)} (hp : Irreducible p) :
    ∃ q : Polynomial B, q.IsPrimitive ∧ Irreducible q ∧
      ∃ c : FractionRing B, c ≠ 0 ∧ q.map (algebraMap B (FractionRing B)) = Polynomial.C c * p := by
  classical
  let _ : GCDMonoid B := UniqueFactorizationMonoid.toGCDMonoid B
  set E := FractionRing B
  set q₀ : Polynomial B := IsLocalization.integerNormalization (nonZeroDivisors B) p
  obtain ⟨b, hb, hq₀_map⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) p
  change Polynomial.map (algebraMap B E) q₀ = b • p at hq₀_map
  have hb0 : (b : B) ≠ 0 := nonZeroDivisors.ne_zero hb
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hq₀_map
    have hbE : algebraMap B E b ≠ 0 := fun h => hb0 (IsFractionRing.injective B E (by rw [h, map_zero]))
    have : Polynomial.C (algebraMap B E b) * p = 0 := by
      rw [← Polynomial.smul_eq_C_mul, IsScalarTower.algebraMap_smul E b p, ← hq₀_map]
    rcases mul_eq_zero.mp this with hC | hp0
    · exact hbE (Polynomial.C_eq_zero.mp hC)
    · exact hp.ne_zero hp0
  -- Compute GCD `g` of all coefficients of `q₀`
  let g : B := q₀.support.toList.foldr (fun k acc => GCDMonoid.gcd (q₀.coeff k) acc) 0
  have hg_dvd_list : ∀ (l : List ℕ) (k : ℕ), k ∈ l →
      l.foldr (fun k acc => GCDMonoid.gcd (q₀.coeff k) acc) 0 ∣ q₀.coeff k := by
    intro l
    induction l with
    | nil => intro _ hk; exact (List.not_mem_nil hk).elim
    | cons a t ih =>
      intro k hk
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hk with rfl | ht
      · exact GCDMonoid.gcd_dvd_left _ _
      · exact (GCDMonoid.gcd_dvd_right _ _).trans (ih k ht)
  have hdvd_g_list : ∀ (l : List ℕ) (r : B), (∀ k ∈ l, r ∣ q₀.coeff k) →
      r ∣ l.foldr (fun k acc => GCDMonoid.gcd (q₀.coeff k) acc) 0 := by
    intro l
    induction l with
    | nil => intro r _; exact dvd_zero r
    | cons a t ih =>
      intro r hr
      simp only [List.foldr_cons]
      exact GCDMonoid.dvd_gcd (hr a List.mem_cons_self)
        (ih r fun k hk => hr k (List.mem_cons_of_mem a hk))
  have hg_dvd : ∀ k : ℕ, g ∣ q₀.coeff k := by
    intro k
    by_cases hk : k ∈ q₀.support
    · exact hg_dvd_list _ k (Finset.mem_toList.mpr hk)
    · rw [Polynomial.notMem_support_iff.mp hk]; exact dvd_zero g
  have hdvd_g : ∀ r : B, (∀ k : ℕ, r ∣ q₀.coeff k) → r ∣ g := fun r hr =>
    hdvd_g_list _ r fun k _ => hr k
  have hg0 : g ≠ 0 := by
    intro h0
    apply hq₀_ne
    ext k
    have := hg_dvd k
    rw [h0, zero_dvd_iff] at this
    simpa using this
  -- Define `q` by dividing each coefficient of `q₀` by `g`
  let qCoeff : ℕ → B := fun k => Classical.choose (hg_dvd k)
  have hqCoeff : ∀ k, q₀.coeff k = g * qCoeff k := fun k => Classical.choose_spec (hg_dvd k)
  let q : Polynomial B := ∑ k ∈ q₀.support, Polynomial.monomial k (qCoeff k)
  have hq_coeff : ∀ k, q.coeff k = qCoeff k := by
    intro k
    change (Polynomial.lcoeff B k) q = qCoeff k
    simp only [q, map_sum, Polynomial.lcoeff_apply]
    by_cases hk : k ∈ q₀.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne; exact Finsupp.single_eq_of_ne (Ne.symm hne)
      · intro hnot; exact (hnot hk).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : g * qCoeff k = 0 := by rw [← hqCoeff k, Polynomial.notMem_support_iff.mp hk]
        exact ((mul_eq_zero.mp h0).resolve_left hg0).symm
      · intro j hj
        exact Finsupp.single_eq_of_ne fun h => hk (h ▸ hj)
  have hq₀_eq : q₀ = Polynomial.C g * q := by
    ext k
    rw [Polynomial.coeff_C_mul, hq_coeff, hqCoeff]
  have hq_prim : q.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hr_coeff : ∀ k, r ∣ q.coeff k := fun k => by
      obtain ⟨s, hs⟩ := hr
      exact ⟨s.coeff k, by rw [hs, Polynomial.coeff_C_mul]⟩
    have hrg : g * r ∣ g := hdvd_g (g * r) fun k => by
      rw [hqCoeff k, ← hq_coeff k]
      exact mul_dvd_mul_left g (hr_coeff k)
    obtain ⟨t, ht⟩ := hrg
    have hrt : r * t = 1 := mul_left_cancel₀ hg0 (by linear_combination -ht)
    exact isUnit_iff_exists_inv.mpr ⟨t, hrt⟩
  have hgE0 : algebraMap B E g ≠ 0 := fun h =>
    hg0 (IsFractionRing.injective B E (by rw [h, map_zero]))
  have hbE0 : algebraMap B E b ≠ 0 := fun h =>
    hb0 (IsFractionRing.injective B E (by rw [h, map_zero]))
  set c : E := (algebraMap B E g)⁻¹ * algebraMap B E b
  have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero hgE0) hbE0
  have hq_map : q.map (algebraMap B E) = Polynomial.C c * p := by
    have h1 : Polynomial.C (algebraMap B E g) * q.map (algebraMap B E) =
        Polynomial.C (algebraMap B E b) * p := by
      rw [← Polynomial.map_C, ← Polynomial.map_mul, ← hq₀_eq, hq₀_map, Algebra.smul_def]
      rfl
    have hinv := congr_arg (Polynomial.C (algebraMap B E g)⁻¹ * ·) h1
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hgE0, map_one, one_mul] at hinv
    exact hinv
  have hq_irr : Irreducible q := by
    rw [hq_prim.irreducible_iff_irreducible_map_fraction_map (K := E), hq_map]
    exact (associated_unit_mul_left p (Polynomial.C c)
      (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))).symm.irreducible hp
  exact ⟨q, hq_prim, hq_irr, c, hc0, hq_map⟩

/-- Existence and principal-ideal characterization of the Chow form for any admissible prime
ideal `𝔭` of dimension `m` over a PID `R₀`. -/
theorem exists_chowForm [IsPrincipalIdealRing R₀]
    {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) :
    ∃ F : MvPolynomial (Fin (m + 1) × Fin 4) R₀,
      F ≠ 0 ∧ Irreducible F ∧ (∀ G, phiChow 𝔭 m G = 0 ↔ F ∣ G) := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (FractionRing R₀) (FuncField 𝔭) := (baseFieldMap h𝔭).toAlgebra
  obtain ⟨f, hf⟩ := hdim
  set K₀ := FractionRing R₀
  set L := FuncField 𝔭
  set B := MvPolynomial (baseVar m) R₀
  set E := FractionRing B
  set Su := MvPolynomial (Fin (m + 1) × Fin 3) L
  set Lu := FractionRing Su
  -- Base restriction of `phiChow` to `B = R₀[baseVar m]`
  let phiB : B →+* Su :=
    (phiChow 𝔭 m).toRingHom.comp
      ((splitPolyEquiv R₀ m).symm.toAlgHom.toRingHom.comp Polynomial.C)
  -- Compare `phiB` with `phiBase K₀ L (xiAff 𝔭) m` composed with `MvPolynomial.map (algebraMap R₀ K₀)`
  have hphiB_eq : ∀ g : B, phiB g =
      phiBase K₀ L (xiAff 𝔭) m (g.map (algebraMap R₀ K₀)) := by
    intro g
    have hcomp : phiB =
        (phiBase K₀ L (xiAff 𝔭) m : _ →+* _).comp (MvPolynomial.map (algebraMap R₀ K₀)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [phiB, RingHom.comp_apply, MvPolynomial.map_C]
        change (phiChow 𝔭 m) ((splitPolyEquiv R₀ m).symm (Polynomial.C (MvPolynomial.C c))) = _
        have hC : (splitPolyEquiv R₀ m).symm (Polynomial.C (MvPolynomial.C c)) =
            MvPolynomial.C c := by
          apply (splitPolyEquiv R₀ m).injective
          simp [splitPolyEquiv, MvPolynomial.optionEquivLeft_C]
        rw [hC]
        simp only [phiChow, phiBase, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        change MvPolynomial.C (algebraMap R₀ L c) =
          MvPolynomial.C (baseFieldMap h𝔭 (algebraMap R₀ K₀ c))
        congr 1
        rw [baseFieldMap, IsLocalization.lift_eq]
        rfl
      · intro v
        simp only [phiB, RingHom.comp_apply, MvPolynomial.map_X]
        change (phiChow 𝔭 m) ((splitPolyEquiv R₀ m).symm (Polynomial.C (MvPolynomial.X v))) = _
        have hX : (splitPolyEquiv R₀ m).symm (Polynomial.C (MvPolynomial.X v)) =
            MvPolynomial.X (varSplitEquiv m (some v)) := by
          apply (splitPolyEquiv R₀ m).injective
          simp [splitPolyEquiv, MvPolynomial.optionEquivLeft_X_some]
        rw [hX]
        cases v with
        | inl p =>
          rcases p with ⟨j, i⟩
          simp [varSplitEquiv, phiChow, phiBase]
        | inr j =>
          simp [varSplitEquiv, phiChow, phiBase]
          rfl
    exact RingHom.congr_fun hcomp g
  have hphiB_inj : Function.Injective phiB := by
    intro g₁ g₂ h
    rw [hphiB_eq, hphiB_eq] at h
    have h1 := phiBase_injective f hf.1 h
    exact MvPolynomial.map_injective _ (IsFractionRing.injective R₀ K₀) h1
  -- Lift `phiB : B →+* Su ↪ Lu` to a field embedding `embE : E →+* Lu`
  let embE : E →+* Lu :=
    IsLocalization.lift (M := nonZeroDivisors B)
      (g := (algebraMap Su Lu).comp phiB) fun y => by
        have hy0 : (y : B) ≠ 0 := nonZeroDivisors.ne_zero y.2
        have h1 : phiB y ≠ 0 := fun h => hy0 (hphiB_inj (by rw [h, map_zero]))
        have h2 : algebraMap Su Lu (phiB y) ≠ 0 := fun h =>
          h1 (IsFractionRing.injective Su Lu (by rw [h, map_zero]))
        exact isUnit_iff_ne_zero.mpr h2
  let _ : Algebra E Lu := embE.toAlgebra
  -- Show `w_last := algebraMap Su Lu (linForm L (xiAff 𝔭) (m+1) (Fin.last m))` is integral over `E`
  set w_last : Lu := algebraMap Su Lu (linForm L (xiAff 𝔭) (m + 1) (Fin.last m))
  set x : baseVar m → Lu := fun v =>
    algebraMap Su Lu (phiBase K₀ L (xiAff 𝔭) m (MvPolynomial.X v))
  have htb : IsTranscendenceBasis K₀ x :=
    isAlgebraic_fractionRing_over_phiBase f hf.1 hf.isAlgebraic
  have hw_alg : IsAlgebraic E w_last := by
    obtain ⟨p0, hp0_ne, hp0_eval⟩ := htb.isAlgebraic.isAlgebraic w_last
    -- Every element of `adjoin K₀ (range x)` lies in the range of `embE : E →+* Lu`!
    have hK₀_mem : ∀ r : K₀, ∃ e : E, embE e = algebraMap K₀ Lu r := by
      intro r
      obtain ⟨⟨a, d⟩, hr⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R₀) r
      dsimp only at hr
      have hd0 : (d : R₀) ≠ 0 := nonZeroDivisors.ne_zero d.2
      have hCd_ne : (MvPolynomial.C (d : R₀) : B) ≠ 0 := fun h0 =>
        hd0 (MvPolynomial.C_eq_zero.mp h0)
      have hCd_mem : (MvPolynomial.C (d : R₀) : B) ∈ nonZeroDivisors B :=
        mem_nonZeroDivisors_of_ne_zero hCd_ne
      refine ⟨IsLocalization.mk' E (MvPolynomial.C a) ⟨MvPolynomial.C (d : R₀), hCd_mem⟩, ?_⟩
      rw [← hr, IsFractionRing.mk'_eq_div, IsFractionRing.mk'_eq_div, map_div₀, map_div₀]
      have hC_emb : ∀ t : R₀, embE (algebraMap B E (MvPolynomial.C t)) =
          algebraMap K₀ Lu (algebraMap R₀ K₀ t) := by
        intro t
        dsimp only [embE]
        rw [IsLocalization.lift_eq, RingHom.comp_apply, hphiB_eq, MvPolynomial.map_C,
          phiBase, MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply K₀ Su Lu]
      rw [hC_emb a, hC_emb d]
    have hmem_range : ∀ z ∈ Algebra.adjoin K₀ (Set.range x), ∃ e : E, embE e = z := by
      intro z hz
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨v, rfl⟩
        refine ⟨algebraMap B E (MvPolynomial.X v), ?_⟩
        dsimp only [embE]
        rw [IsLocalization.lift_eq, RingHom.comp_apply, hphiB_eq, MvPolynomial.map_X]
      · exact hK₀_mem
      · rintro _ _ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
        exact ⟨e₁ + e₂, map_add embE e₁ e₂⟩
      · rintro _ _ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
        exact ⟨e₁ * e₂, map_mul embE e₁ e₂⟩
    -- Build the injective pullback ring hom `pull : adjoin K₀ (range x) →+* E`
    let A := Algebra.adjoin K₀ (Set.range x)
    let pullFun : A → E := fun z => Classical.choose (hmem_range z.1 z.2)
    have hpull_spec : ∀ z : A, embE (pullFun z) = z.1 :=
      fun z => Classical.choose_spec (hmem_range z.1 z.2)
    let pull : A →+* E :=
      { toFun := pullFun
        map_one' := embE.injective (by rw [hpull_spec, map_one]; rfl)
        map_mul' := fun z₁ z₂ => embE.injective (by rw [map_mul, hpull_spec, hpull_spec, hpull_spec]; rfl)
        map_zero' := embE.injective (by rw [hpull_spec, map_zero]; rfl)
        map_add' := fun z₁ z₂ => embE.injective (by rw [map_add, hpull_spec, hpull_spec, hpull_spec]; rfl) }
    have hpull_inj : Function.Injective pull := by
      intro z₁ z₂ h
      have h' : pullFun z₁ = pullFun z₂ := h
      exact Subtype.ext (by rw [← hpull_spec z₁, ← hpull_spec z₂, h'])
    refine ⟨p0.map pull, fun h0 => hp0_ne ((Polynomial.map_injective pull hpull_inj) (by simpa using h0)), ?_⟩
    have hcompat : Polynomial.aeval w_last (p0.map pull) = Polynomial.aeval w_last p0 := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
      ext z
      exact hpull_spec z
    rw [hcompat, hp0_eval]
  -- Now `pE := minpoly E w_last` is irreducible; lift via Gauss's lemma to primitive irreducible `q : Polynomial B`
  have hw_int : IsIntegral E w_last := hw_alg.isIntegral
  have hpE_irr : Irreducible (minpoly E w_last) := minpoly.irreducible hw_int
  obtain ⟨q, hq_prim, hq_irr, c, hc0, hq_map⟩ := exists_primitive_of_irreducible_fraction hpE_irr
  -- Pull `q` back to `F ∈ MvPolynomial (Fin (m+1) × Fin 4) R₀`
  let F : MvPolynomial (Fin (m + 1) × Fin 4) R₀ := (splitPolyEquiv R₀ m).symm q
  have hF_irr : Irreducible F :=
    (MulEquiv.irreducible_iff (splitPolyEquiv R₀ m).symm.toMulEquiv).mpr hq_irr
  refine ⟨F, hF_irr.ne_zero, hF_irr, ?_⟩
  intro G
  let g : Polynomial B := splitPolyEquiv R₀ m G
  -- Compatibility: `algebraMap Su Lu (phiChow 𝔭 m G) = Polynomial.aeval w_last (g.map (algebraMap B E))`
  have heval_compat : algebraMap Su Lu (phiChow 𝔭 m G) =
      Polynomial.aeval w_last (g.map (algebraMap B E)) := by
    have hG_eq : G = (splitPolyEquiv R₀ m).symm g := ((splitPolyEquiv R₀ m).symm_apply_apply G).symm
    rw [hG_eq]
    induction g using Polynomial.induction_on' with
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, Polynomial.map_add, map_add, ih₁, ih₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow,
        map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      congr 1
      · change algebraMap Su Lu (phiB a) = embE (algebraMap B E a)
        dsimp only [embE]
        rw [IsLocalization.lift_eq]
        rfl
      · congr 1
        have hXnone : (splitPolyEquiv R₀ m).symm Polynomial.X = MvPolynomial.X (Fin.last m, 0) := by
          apply (splitPolyEquiv R₀ m).injective
          simp [splitPolyEquiv, varSplitEquiv, MvPolynomial.optionEquivLeft_X_none]
        rw [hXnone]
        simp only [phiChow, MvPolynomial.aeval_X, Fin.cases_zero]
        rfl
  let _ : GCDMonoid B := UniqueFactorizationMonoid.toGCDMonoid B
  have hzero_iff : phiChow 𝔭 m G = 0 ↔ Polynomial.aeval w_last (g.map (algebraMap B E)) = 0 := by
    rw [← heval_compat]
    exact ⟨fun h => by rw [h, map_zero],
      fun h => IsFractionRing.injective Su Lu (by rw [h, map_zero])⟩
  rw [hzero_iff, ← minpoly.dvd_iff]
  have hdvd_pE : minpoly E w_last ∣ g.map (algebraMap B E) ↔
      q.map (algebraMap B E) ∣ g.map (algebraMap B E) := by
    rw [hq_map]
    exact (associated_unit_mul_left (minpoly E w_last) (Polynomial.C c)
      (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))).dvd_iff_dvd_left.symm
  rw [hdvd_pE, ← hq_prim.dvd_iff_fraction_map_dvd_fraction_map (K := E)]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨(splitPolyEquiv R₀ m).symm h, by
      apply (splitPolyEquiv R₀ m).injective
      simpa [F, g] using hh⟩
  · rintro ⟨H, hH⟩
    exact ⟨splitPolyEquiv R₀ m H, by
      simpa [F, g] using congr_arg (splitPolyEquiv R₀ m) hH⟩

/-- The Chow form `F_𝔭 ∈ R₀[u^{(0)}, ..., u^{(m)}]` of an admissible prime `𝔭` of dimension `m`. -/
noncomputable def chowForm [IsPrincipalIdealRing R₀]
    {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) : MvPolynomial (Fin (m + 1) × Fin 4) R₀ :=
  Classical.choose (exists_chowForm h𝔭 hdim)

lemma chowForm_ne_zero [IsPrincipalIdealRing R₀]
    {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) : chowForm h𝔭 hdim ≠ 0 :=
  (Classical.choose_spec (exists_chowForm h𝔭 hdim)).1

lemma chowForm_irreducible [IsPrincipalIdealRing R₀]
    {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) : Irreducible (chowForm h𝔭 hdim) :=
  (Classical.choose_spec (exists_chowForm h𝔭 hdim)).2.1

lemma phiChow_eq_zero_iff_dvd [IsPrincipalIdealRing R₀]
    {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) (G : MvPolynomial (Fin (m + 1) × Fin 4) R₀) :
    phiChow 𝔭 m G = 0 ↔ chowForm h𝔭 hdim ∣ G :=
  (Classical.choose_spec (exists_chowForm h𝔭 hdim)).2.2 G

lemma chowForm_unique [IsPrincipalIdealRing R₀]
    {𝔭 : Ideal (MvPolynomial (Fin 4) R₀)} (h𝔭 : AdmissiblePrime 𝔭)
    {m : ℕ} (hdim : HasDim h𝔭 m) {G : MvPolynomial (Fin (m + 1) × Fin 4) R₀}
    (hGirr : Irreducible G) (hG0 : phiChow 𝔭 m G = 0) :
    Associated (chowForm h𝔭 hdim) G := by
  have hdvd : chowForm h𝔭 hdim ∣ G := (phiChow_eq_zero_iff_dvd h𝔭 hdim G).mp hG0
  obtain ⟨u, hu⟩ := hdvd
  have hu_unit : IsUnit u := by
    rcases hGirr.isUnit_or_isUnit hu with hF | hu'
    · exact ((chowForm_irreducible h𝔭 hdim).not_isUnit hF).elim
    · exact hu'
  exact ⟨hu_unit.unit, hu.symm⟩

end ChowFormExistence

end Nesterenko1996.ChowForm
