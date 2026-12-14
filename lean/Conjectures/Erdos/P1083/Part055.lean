import Mathlib
import Conjectures.Erdos.P1083.Part046
import Conjectures.Erdos.P1083.Part048
import Conjectures.Erdos.P1083.Part049

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.PointProjectionAux
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
local instance ddLocal731x6z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
namespace PointProjection
theorem finSuccEquiv_rename {n : ℕ} (f : Poly n) :
    MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.rename Fin.succ f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, MvPolynomial.finSuccEquiv_X_succ]
theorem cons_degree {n : ℕ} (d : Fin n →₀ ℕ) (j : ℕ) :
    (d.cons j).degree = j + d.degree := by
  simp only [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
    smul_eq_mul, mul_one, Finsupp.sum_cons]
theorem homogeneous_component_mem {n : ℕ} (I : Ideal (Poly n))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
    (f : Poly n) (hf : f ∈ I) (D : ℕ) : MvPolynomial.homogeneousComponent D f ∈ I := by
  have hh := hI D hf
  change GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) D f ∈ I at hh
  rw [GradedRing.proj_apply] at hh
  change (MvPolynomial.decomposition.decompose' f D : Poly n) ∈ I at hh
  rwa [MvPolynomial.decomposition.decompose'_apply] at hh
theorem coeff_homogeneousComponent {n : ℕ} (f : Poly (n+1)) (j d : ℕ) :
    (MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.homogeneousComponent (j+d) f)).coeff j =
      MvPolynomial.homogeneousComponent d ((MvPolynomial.finSuccEquiv ℂ n f).coeff j) := by
  ext a
  rw [MvPolynomial.finSuccEquiv_coeff_coeff,
    MvPolynomial.coeff_homogeneousComponent,
    MvPolynomial.coeff_homogeneousComponent,
    MvPolynomial.finSuccEquiv_coeff_coeff, cons_degree]
  simp only [Nat.add_left_cancel_iff]
theorem homogeneousComponent_degree_le {n : ℕ} (f : Poly (n+1))
    (j D : ℕ) (hf : (MvPolynomial.finSuccEquiv ℂ n f).degree ≤ j) :
    (MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.homogeneousComponent D f)).degree ≤ j := by
  rw [Polynomial.degree_le_iff_coeff_zero] at hf ⊢
  intro i hi
  ext a
  rw [MvPolynomial.finSuccEquiv_coeff_coeff,
    MvPolynomial.coeff_homogeneousComponent]
  have hzero : f.coeff (a.cons i) = 0 := by
    rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
    rw [hf i hi]
    rfl
  simp [hzero]
def partialElimination {n : ℕ} (I : Ideal (Poly (n+1))) (j : ℕ) : Ideal (Poly n) :=
  (I.map (MvPolynomial.finSuccEquiv ℂ n).toRingHom).leadingCoeffNth j
def stableElimination {n : ℕ} (I : Ideal (Poly (n+1))) : Ideal (Poly n) :=
  (I.map (MvPolynomial.finSuccEquiv ℂ n).toRingHom).leadingCoeff
theorem partialElimination_zero {n : ℕ} (I : Ideal (Poly (n+1))) :
    partialElimination I 0 = I.comap (MvPolynomial.rename Fin.succ) := by
  ext f
  rw [partialElimination, Ideal.mem_leadingCoeffNth_zero, Ideal.mem_comap]
  rw [Ideal.mem_map_iff_of_surjective (MvPolynomial.finSuccEquiv ℂ n).toRingHom
    (MvPolynomial.finSuccEquiv ℂ n).surjective]
  constructor
  · rintro ⟨g, hg, heq⟩
    change MvPolynomial.finSuccEquiv ℂ n g = Polynomial.C f at heq
    have hg' : g = MvPolynomial.rename Fin.succ f := by
      apply (MvPolynomial.finSuccEquiv ℂ n).injective
      exact heq.trans (finSuccEquiv_rename f).symm
    rwa [hg'] at hg
  · intro hf
    exact ⟨MvPolynomial.rename Fin.succ f, hf, finSuccEquiv_rename f⟩
theorem mem_partialElimination_iff {n : ℕ} (I : Ideal (Poly (n+1)))
    (j : ℕ) (f : Poly n) : f ∈ partialElimination I j ↔
      ∃ g ∈ I, (MvPolynomial.finSuccEquiv ℂ n g).degree ≤ j ∧
        (MvPolynomial.finSuccEquiv ℂ n g).coeff j = f := by
  change f ∈ (I.map (MvPolynomial.finSuccEquiv ℂ n).toRingHom).leadingCoeffNth j ↔ _
  simp only [Ideal.leadingCoeffNth, Ideal.degreeLE, Submodule.mem_map,
    Submodule.mem_inf, Polynomial.mem_degreeLE, Ideal.mem_ofPolynomial,
    Polynomial.lcoeff_apply]
  constructor
  · rintro ⟨F, ⟨hFdeg, hFI⟩, hFcoeff⟩
    obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      (MvPolynomial.finSuccEquiv ℂ n).surjective).mp hFI
    exact ⟨g, hg, hFdeg, hFcoeff⟩
  · rintro ⟨g, hg, hdeg, hcoeff⟩
    exact ⟨MvPolynomial.finSuccEquiv ℂ n g,
      ⟨hdeg, Ideal.mem_map_of_mem _ hg⟩, hcoeff⟩
theorem partialElimination_mono {n : ℕ} (I : Ideal (Poly (n+1))) :
    Monotone (partialElimination I) := by
  intro i j hij
  exact Ideal.leadingCoeffNth_mono _ hij
theorem partialElimination_le_stable {n : ℕ} (I : Ideal (Poly (n+1))) (j : ℕ) :
    partialElimination I j ≤ stableElimination I :=
  le_iSup (fun j => partialElimination I j) j
theorem partialElimination_homogeneous {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (j : ℕ) :
    (partialElimination I j).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) := by
  rw [Ideal.isHomogeneous_iff_forall_subset]
  intro d f hf
  change GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin n) ℂ) d f ∈ partialElimination I j
  rw [GradedRing.proj_apply]
  change (MvPolynomial.decomposition.decompose' f d : Poly n) ∈ partialElimination I j
  rw [MvPolynomial.decomposition.decompose'_apply]
  obtain ⟨g, hg, hdeg, hcoeff⟩ := (mem_partialElimination_iff I j f).mp hf
  apply (mem_partialElimination_iff I j _).mpr
  exact ⟨MvPolynomial.homogeneousComponent (j+d) g,
    homogeneous_component_mem I hI g hg (j+d),
    homogeneousComponent_degree_le g j (j+d) hdeg,
    by rw [coeff_homogeneousComponent, hcoeff]⟩
theorem homogeneous_partialElimination_witness {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (j d : ℕ) (f : Poly n) (hf : f ∈ partialElimination I j)
    (hhom : f.IsHomogeneous d) :
    ∃ g ∈ I, g.IsHomogeneous (j+d) ∧
      (MvPolynomial.finSuccEquiv ℂ n g).degree ≤ j ∧
      (MvPolynomial.finSuccEquiv ℂ n g).coeff j = f := by
  obtain ⟨g, hg, hdeg, hcoeff⟩ := (mem_partialElimination_iff I j f).mp hf
  refine ⟨MvPolynomial.homogeneousComponent (j+d) g, ?_,
    MvPolynomial.homogeneousComponent_isHomogeneous _ _,
    homogeneousComponent_degree_le g j (j+d) hdeg, ?_⟩
  · exact homogeneous_component_mem I hI g hg (j+d)
  · rw [coeff_homogeneousComponent, hcoeff,
      MvPolynomial.homogeneousComponent_eq_self hhom]
theorem stableElimination_eq_iSup {n : ℕ} (I : Ideal (Poly (n+1))) :
    stableElimination I = ⨆ j, partialElimination I j := rfl
theorem partialElimination_stabilizes {n : ℕ} (I : Ideal (Poly (n+1))) :
    ∃ s : ℕ, ∀ j : ℕ, s ≤ j → partialElimination I j = stableElimination I := by
  let chain : ℕ →o Submodule (Poly n) (Poly n) :=
    ⟨partialElimination I, partialElimination_mono I⟩
  obtain ⟨s, hs⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (Poly n) (Poly n)) chain
  have hstable : stableElimination I = partialElimination I s := by
    rw [stableElimination_eq_iSup]
    apply le_antisymm
    · apply iSup_le
      intro j
      by_cases hj : j ≤ s
      · exact partialElimination_mono I hj
      · exact le_of_eq ((hs j (by omega)).symm)
    · exact le_iSup (partialElimination I) s
  exact ⟨s, fun j hj => (hs j hj).symm.trans hstable.symm⟩
theorem finrank_map_add_finrank_inf_ker {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : Submodule K V) [Module.Finite K A] (f : V →ₗ[K] W) :
    Module.finrank K (A.map f) + Module.finrank K ↥(A ⊓ LinearMap.ker f) =
      Module.finrank K A := by
  have h := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have he : (LinearMap.ker f).comap A.subtype =
      (A ⊓ LinearMap.ker f).comap A.subtype := by
    ext x
    simp only [Submodule.mem_comap, Submodule.mem_inf, Submodule.coe_subtype,
      and_iff_right x.property]
  rw [he, (Submodule.comapSubtypeEquivOfLe
    (show A ⊓ LinearMap.ker f ≤ A from inf_le_left)).finrank_eq] at h
  exact h
def homogeneousBound (n D : ℕ) (j : WithBot ℕ) : Submodule ℂ (Poly (n+1)) :=
  MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ D ⊓
    (((Polynomial.degreeLE (Poly n) j).restrictScalars ℂ).comap
      (MvPolynomial.finSuccEquiv ℂ n).toLinearMap)
theorem mem_homogeneousBound {n D : ℕ} {j : WithBot ℕ} {f : Poly (n+1)} :
    f ∈ homogeneousBound n D j ↔
      f.IsHomogeneous D ∧ (MvPolynomial.finSuccEquiv ℂ n f).degree ≤ j := by
  simp only [homogeneousBound, Submodule.mem_inf, Submodule.mem_comap,
    Submodule.restrictScalars_mem, MvPolynomial.mem_homogeneousSubmodule,
    Polynomial.mem_degreeLE, AlgEquiv.toLinearMap_apply]
instance homogeneousBound_finite (n D : ℕ) (j : WithBot ℕ) :
    Module.Finite ℂ (homogeneousBound n D j) :=
  Module.Finite.of_injective (Submodule.inclusion (show homogeneousBound n D j ≤
    MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ D from inf_le_left))
      (Submodule.inclusion_injective _)
theorem homogeneousBound_mono (n D : ℕ) {i j : WithBot ℕ} (hij : i ≤ j) :
    homogeneousBound n D i ≤ homogeneousBound n D j := by
  intro f hf
  rw [mem_homogeneousBound] at hf ⊢
  exact ⟨hf.1, hf.2.trans hij⟩
def coefficient (n j : ℕ) : Poly (n+1) →ₗ[ℂ] Poly n :=
  ((Polynomial.lcoeff (Poly n) j).restrictScalars ℂ).comp
    (MvPolynomial.finSuccEquiv ℂ n).toLinearMap
theorem coefficient_apply {n j : ℕ} (f : Poly (n+1)) :
    coefficient n j f = (MvPolynomial.finSuccEquiv ℂ n f).coeff j := rfl
def centerLift {n : ℕ} (j : ℕ) (f : Poly n) : Poly (n+1) :=
  MvPolynomial.X 0 ^ j * MvPolynomial.rename Fin.succ f
theorem finSuccEquiv_centerLift {n : ℕ} (j : ℕ) (f : Poly n) :
    MvPolynomial.finSuccEquiv ℂ n (centerLift j f) = Polynomial.monomial j f := by
  rw [centerLift, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero,
    finSuccEquiv_rename, mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
theorem centerLift_homogeneous {n d : ℕ} (j : ℕ) (f : Poly n)
    (hf : f.IsHomogeneous d) : (centerLift j f).IsHomogeneous (j+d) := by
  have hh := (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (n+1))).pow j
  have hh' : (MvPolynomial.X (0 : Fin (n+1)) ^ j : Poly (n+1)).IsHomogeneous j := by
    simpa using hh
  exact hh'.mul hf.rename_isHomogeneous
theorem centerLift_mem_bound {n d : ℕ} (j : ℕ) (f : Poly n)
    (hf : f.IsHomogeneous d) : centerLift j f ∈ homogeneousBound n (j+d) j := by
  rw [mem_homogeneousBound]
  exact ⟨centerLift_homogeneous j f hf, by
    rw [finSuccEquiv_centerLift]
    exact Polynomial.degree_monomial_le _ _⟩
theorem coefficient_bound_map {n D j : ℕ} (hj : j ≤ D) :
    (homogeneousBound n D j).map (coefficient n j) =
      MvPolynomial.homogeneousSubmodule (Fin n) ℂ (D-j) := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact (mem_homogeneousBound.mp hg).1.finSuccEquiv_coeff_isHomogeneous
      j (D-j) (Nat.add_sub_of_le hj)
  · intro hf
    have hfhom := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hf
    refine ⟨centerLift j f, ?_, ?_⟩
    · change centerLift j f ∈ homogeneousBound n D j
      simpa only [Nat.add_sub_of_le hj] using centerLift_mem_bound j f hfhom
    · rw [coefficient_apply, finSuccEquiv_centerLift, Polynomial.coeff_monomial]
      simp
theorem coefficient_ideal_bound_map {n D j : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (hj : j ≤ D) :
    (homogeneousBound n D j ⊓ I.restrictScalars ℂ).map (coefficient n j) =
      MvPolynomial.homogeneousSubmodule (Fin n) ℂ (D-j) ⊓
        (partialElimination I j).restrictScalars ℂ := by
  ext f
  constructor
  · rintro ⟨g, ⟨hg, hgI⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← coefficient_bound_map hj]
      exact Submodule.mem_map.mpr ⟨g, hg, rfl⟩
    · exact (mem_partialElimination_iff I j _).mpr
        ⟨g, hgI, (mem_homogeneousBound.mp hg).2, rfl⟩
  · rintro ⟨hfhom, hfI⟩
    obtain ⟨g, hgI, hhom, hdeg, hcoeff⟩ := homogeneous_partialElimination_witness
      I hI j (D-j) f hfI ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hfhom)
    refine ⟨g, ⟨?_, hgI⟩, hcoeff⟩
    change g ∈ homogeneousBound n D j
    rw [mem_homogeneousBound]
    exact ⟨by simpa only [Nat.add_sub_of_le hj] using hhom, hdeg⟩
theorem coefficient_bound_ker_succ (n D j : ℕ) :
    homogeneousBound n D ((j+1 : ℕ) : WithBot ℕ) ⊓ LinearMap.ker (coefficient n (j+1)) =
      homogeneousBound n D j := by
  ext f
  constructor
  · rintro ⟨hf, hz⟩
    change f ∈ homogeneousBound n D ((j+1 : ℕ) : WithBot ℕ) at hf
    rw [mem_homogeneousBound] at hf ⊢
    refine ⟨hf.1, (Polynomial.degree_le_iff_coeff_zero _ _).mpr ?_⟩
    intro i hi
    have hji : j < i := by exact_mod_cast hi
    by_cases he : i = j+1
    · subst i
      exact LinearMap.mem_ker.mp hz
    · exact (Polynomial.degree_le_iff_coeff_zero _ _).mp hf.2 i
        (by exact_mod_cast (show j+1 < i by omega))
  · intro hf
    refine ⟨homogeneousBound_mono n D (by exact_mod_cast Nat.le_succ j) hf, ?_⟩
    change coefficient n (j+1) f = 0
    rw [coefficient_apply]
    exact Polynomial.coeff_eq_zero_of_degree_lt
      ((mem_homogeneousBound.mp hf).2.trans_lt (by exact_mod_cast Nat.lt_succ_self j))
theorem coefficient_bound_ker_zero (n D : ℕ) :
    homogeneousBound n D 0 ⊓ LinearMap.ker (coefficient n 0) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro f ⟨hf, hz⟩
  have hconst := Polynomial.eq_C_of_degree_le_zero (mem_homogeneousBound.mp hf).2
  have hcoeff : (MvPolynomial.finSuccEquiv ℂ n f).coeff 0 = 0 := LinearMap.mem_ker.mp hz
  have heq : MvPolynomial.finSuccEquiv ℂ n f = 0 := by
    rw [hconst, hcoeff, Polynomial.C_0]
  exact (MvPolynomial.finSuccEquiv ℂ n).injective (by simpa using heq)
def quotientBound {n : ℕ} (I : Ideal (Poly (n+1))) (D : ℕ) (j : WithBot ℕ) :
    Submodule ℂ (Poly (n+1) ⧸ I) :=
  (homogeneousBound n D j).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap
instance quotientBound_finite {n : ℕ} (I : Ideal (Poly (n+1)))
    (D : ℕ) (j : WithBot ℕ) : Module.Finite ℂ (quotientBound I D j) := by
  unfold quotientBound
  infer_instance
theorem quotientBound_finrank_add {n : ℕ} (I : Ideal (Poly (n+1)))
    (D : ℕ) (j : WithBot ℕ) :
    Module.finrank ℂ (quotientBound I D j) +
      Module.finrank ℂ ↥(homogeneousBound n D j ⊓ I.restrictScalars ℂ) =
        Module.finrank ℂ (homogeneousBound n D j) := by
  have h := finrank_map_add_finrank_inf_ker (homogeneousBound n D j)
    (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hker : LinearMap.ker (Ideal.Quotient.mkₐ ℂ I).toLinearMap = I.restrictScalars ℂ := by
    ext f
    exact Ideal.Quotient.eq_zero_iff_mem
  rwa [hker] at h
theorem quotientSection_finrank_add {n : ℕ} (I : Ideal (Poly n)) (D : ℕ) :
    Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection I D) +
      Module.finrank ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin n) ℂ D ⊓ I.restrictScalars ℂ) =
        Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ D) := by
  have h := finrank_map_add_finrank_inf_ker (MvPolynomial.homogeneousSubmodule (Fin n) ℂ D)
    (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hker : LinearMap.ker (Ideal.Quotient.mkₐ ℂ I).toLinearMap = I.restrictScalars ℂ := by
    ext f
    exact Ideal.Quotient.eq_zero_iff_mem
  rwa [hker] at h
theorem quotientBound_finrank_zero {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ)) (D : ℕ) :
    Module.finrank ℂ (quotientBound I D 0) =
      Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection (partialElimination I 0) D) := by
  have hbound := finrank_map_add_finrank_inf_ker (homogeneousBound n D 0) (coefficient n 0)
  have hm : (homogeneousBound n D 0).map (coefficient n 0) =
      MvPolynomial.homogeneousSubmodule (Fin n) ℂ D := by
    simpa only [Nat.cast_zero, Nat.sub_zero] using
      (coefficient_bound_map (n := n) (Nat.zero_le D))
  have hmdim := congrArg (fun A : Submodule ℂ (Poly n) => Module.finrank ℂ A) hm
  have hkdim := congrArg (fun A : Submodule ℂ (Poly (n+1)) => Module.finrank ℂ A)
    (coefficient_bound_ker_zero n D)
  rw [hmdim, hkdim, finrank_bot, add_zero] at hbound
  have hideal := finrank_map_add_finrank_inf_ker
    (homogeneousBound n D 0 ⊓ I.restrictScalars ℂ) (coefficient n 0)
  have hmI : (homogeneousBound n D 0 ⊓ I.restrictScalars ℂ).map (coefficient n 0) =
      MvPolynomial.homogeneousSubmodule (Fin n) ℂ D ⊓
        (partialElimination I 0).restrictScalars ℂ := by
    simpa only [Nat.cast_zero, Nat.sub_zero] using
      coefficient_ideal_bound_map I hI (Nat.zero_le D)
  have hmIdim := congrArg (fun A : Submodule ℂ (Poly n) => Module.finrank ℂ A) hmI
  rw [hmIdim] at hideal
  have hk : (homogeneousBound n D 0 ⊓ I.restrictScalars ℂ) ⊓
      LinearMap.ker (coefficient n 0) = ⊥ := by
    calc
      _ = (homogeneousBound n D 0 ⊓ LinearMap.ker (coefficient n 0)) ⊓
          I.restrictScalars ℂ := by ac_rfl
      _ = ⊥ := by rw [coefficient_bound_ker_zero, bot_inf_eq]
  have hkIdim := congrArg (fun A : Submodule ℂ (Poly (n+1)) => Module.finrank ℂ A) hk
  rw [hkIdim, finrank_bot, add_zero] at hideal
  have hq := quotientBound_finrank_add I D 0
  have htarget := quotientSection_finrank_add (partialElimination I 0) D
  have heq : Module.finrank ℂ (quotientBound I D 0) +
      Module.finrank ℂ ↥(homogeneousBound n D 0 ⊓ I.restrictScalars ℂ) =
      Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection (partialElimination I 0) D) +
      Module.finrank ℂ ↥(homogeneousBound n D 0 ⊓ I.restrictScalars ℂ) := by
    calc
      _ = Module.finrank ℂ (homogeneousBound n D 0) := hq
      _ = Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ D) := hbound.symm
      _ = _ := htarget.symm.trans (congrArg (fun a : ℕ =>
        Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection (partialElimination I 0) D) + a) hideal)
  exact Nat.add_right_cancel heq
theorem quotientBound_finrank_succ {n D j : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (hj : j+1 ≤ D) :
    Module.finrank ℂ (quotientBound I D ((j+1 : ℕ) : WithBot ℕ)) =
      Module.finrank ℂ (quotientBound I D j) +
        Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection
          (partialElimination I (j+1)) (D-(j+1))) := by
  have hbound := finrank_map_add_finrank_inf_ker (homogeneousBound n D ((j+1 : ℕ) : WithBot ℕ))
    (coefficient n (j+1))
  have hmdim := congrArg (fun A : Submodule ℂ (Poly n) => Module.finrank ℂ A)
    (coefficient_bound_map (n := n) hj)
  have hkdim := congrArg (fun A : Submodule ℂ (Poly (n+1)) => Module.finrank ℂ A)
    (coefficient_bound_ker_succ n D j)
  rw [hmdim, hkdim] at hbound
  have hideal := finrank_map_add_finrank_inf_ker
    (homogeneousBound n D ((j+1 : ℕ) : WithBot ℕ) ⊓ I.restrictScalars ℂ) (coefficient n (j+1))
  have hmIdim := congrArg (fun A : Submodule ℂ (Poly n) => Module.finrank ℂ A)
    (coefficient_ideal_bound_map I hI hj)
  rw [hmIdim] at hideal
  have hk : (homogeneousBound n D ((j+1 : ℕ) : WithBot ℕ) ⊓ I.restrictScalars ℂ) ⊓
      LinearMap.ker (coefficient n (j+1)) = homogeneousBound n D j ⊓ I.restrictScalars ℂ := by
    calc
      _ = (homogeneousBound n D ((j+1 : ℕ) : WithBot ℕ) ⊓ LinearMap.ker (coefficient n (j+1))) ⊓
          I.restrictScalars ℂ := by ac_rfl
      _ = _ := by rw [coefficient_bound_ker_succ]
  have hkIdim := congrArg (fun A : Submodule ℂ (Poly (n+1)) => Module.finrank ℂ A) hk
  rw [hkIdim] at hideal
  have hq0 := quotientBound_finrank_add I D j
  have hq1 := quotientBound_finrank_add I D ((j+1 : ℕ) : WithBot ℕ)
  have htarget := quotientSection_finrank_add (partialElimination I (j+1)) (D-(j+1))
  apply Nat.add_right_cancel (m := Module.finrank ℂ ↥(homogeneousBound n D ((j+1 : ℕ) : WithBot ℕ) ⊓ I.restrictScalars ℂ))
  calc
    _ = Module.finrank ℂ (homogeneousBound n D ((j+1 : ℕ) : WithBot ℕ)) := hq1
    _ = Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ (D-(j+1))) +
        Module.finrank ℂ (homogeneousBound n D j) := hbound.symm
    _ = (Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection (partialElimination I (j+1)) (D-(j+1))) +
          Module.finrank ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin n) ℂ (D-(j+1)) ⊓ (partialElimination I (j+1)).restrictScalars ℂ)) +
        (Module.finrank ℂ (quotientBound I D j) + Module.finrank ℂ ↥(homogeneousBound n D j ⊓ I.restrictScalars ℂ)) := by
      exact congrArg₂ (fun a b : ℕ => a+b) htarget.symm hq0.symm
    _ = (Module.finrank ℂ (quotientBound I D j) +
          Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection (partialElimination I (j+1)) (D-(j+1)))) +
        (Module.finrank ℂ ↥(MvPolynomial.homogeneousSubmodule (Fin n) ℂ (D-(j+1)) ⊓ (partialElimination I (j+1)).restrictScalars ℂ) +
          Module.finrank ℂ ↥(homogeneousBound n D j ⊓ I.restrictScalars ℂ)) := by ac_rfl
    _ = _ := congrArg (fun a : ℕ =>
      (Module.finrank ℂ (quotientBound I D j) +
        Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection (partialElimination I (j+1)) (D-(j+1)))) + a) hideal
theorem homogeneousBound_full (n D : ℕ) :
    homogeneousBound n D (D : WithBot ℕ) =
      MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ D := by
  apply le_antisymm inf_le_left
  intro f hf
  apply mem_homogeneousBound.mpr
  have hhom := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hf
  refine ⟨hhom, ?_⟩
  apply Polynomial.degree_le_natDegree.trans
  rw [MvPolynomial.natDegree_finSuccEquiv]
  exact_mod_cast (MvPolynomial.degreeOf_le_totalDegree f 0).trans hhom.totalDegree_le
theorem quotientBound_finrank_sum {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (D j : ℕ) (hj : j ≤ D) :
    Module.finrank ℂ (quotientBound I D (j : WithBot ℕ)) =
      ∑ i ∈ Finset.range (j+1), Module.finrank ℂ
        (OAI.PiExponentJets.W64.quotientSection (partialElimination I i) (D-i)) := by
  induction j with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero]
    convert quotientBound_finrank_zero I hI D using 1
  | succ j ih =>
    rw [quotientBound_finrank_succ I hI hj, ih (by omega)]
    rw [Finset.sum_range_succ (n := j+1)]
theorem hilbert_partialElimination {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ)) (D : ℕ) :
    Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection I D) =
      ∑ i ∈ Finset.range (D+1), Module.finrank ℂ
        (OAI.PiExponentJets.W64.quotientSection (partialElimination I i) (D-i)) := by
  have h := quotientBound_finrank_sum I hI D D le_rfl
  unfold quotientBound at h
  rw [homogeneousBound_full] at h
  exact h
theorem hilbert_stableElimination {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (s : ℕ) (hs : ∀ j, s ≤ j → partialElimination I j = stableElimination I)
    (D : ℕ) (hD : s ≤ D) :
    Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection I D) =
      (∑ i ∈ Finset.range s, Module.finrank ℂ
        (OAI.PiExponentJets.W64.quotientSection (partialElimination I i) (D-i))) +
      ∑ i ∈ Finset.range (D-s+1), Module.finrank ℂ
        (OAI.PiExponentJets.W64.quotientSection (stableElimination I) i) := by
  rw [hilbert_partialElimination I hI D]
  have heq : D+1 = s+(D-s+1) := by omega
  rw [heq, Finset.sum_range_add]
  congr 1
  calc
    _ = ∑ i ∈ Finset.range (D-s+1), Module.finrank ℂ
        (OAI.PiExponentJets.W64.quotientSection (stableElimination I) (D-s+1-1-i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hs (s+i) (Nat.le_add_right s i)]
      have hindex : D-(s+i) = D-s+1-1-i := by omega
      rw [hindex]
    _ = _ := Finset.sum_range_reflect (fun i => Module.finrank ℂ
      (OAI.PiExponentJets.W64.quotientSection (stableElimination I) i)) (D-s+1)
theorem chartPullback_zero_eq_eval {n : ℕ} (F : Poly (n+1)) :
    chartPullback 0 F = (MvPolynomial.finSuccEquiv ℂ n F).eval 1 := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [chartPullback, MvPolynomial.finSuccEquiv_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, Polynomial.eval_mul, hf]
    apply congrArg (fun c => (MvPolynomial.finSuccEquiv ℂ n f).eval 1 * c)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [chartPullback, MvPolynomial.finSuccEquiv_X_zero]
    · simp [chartPullback, MvPolynomial.finSuccEquiv_X_succ]
theorem chartPullback_zero_rename {n : ℕ} (f : Poly n) :
    chartPullback 0 (MvPolynomial.rename Fin.succ f) = f := by
  rw [chartPullback_zero_eq_eval, finSuccEquiv_rename, Polynomial.eval_C]
theorem chartHomogenize_mem {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (F : Poly (n+1)) (hF : F ∈ I) (D : ℕ) :
    chartHomogenize (MvPolynomial.X 0) D F ∈ I := by
  unfold chartHomogenize
  apply I.sum_mem
  intro i hi
  exact I.mul_mem_left _ (homogeneous_component_mem I hI F hF i)
theorem chartHomogenize_chartPullback {n : ℕ} (F : Poly (n+1)) (D : ℕ)
    (hD : F.totalDegree ≤ D) :
    chartPullback 0 (chartHomogenize (MvPolynomial.X 0) D F) = chartPullback 0 F := by
  have hx : chartPullback (0 : Fin (n+1)) (MvPolynomial.X 0) = 1 := by simp [chartPullback]
  simp only [chartHomogenize, map_sum, map_mul, map_pow, hx, one_pow, one_mul]
  rw [← map_sum, chart_components_sum F hD]
theorem chart_ideal_homogeneous_lift {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (f : Poly n) (hf : f ∈ I.map (chartPullback 0).toRingHom) :
    ∃ D : ℕ, ∃ F ∈ I, F.IsHomogeneous D ∧ chartPullback 0 F = f := by
  have hsurj : Function.Surjective (chartPullback (0 : Fin (n+1))) :=
    fun f => ⟨MvPolynomial.rename Fin.succ f, chartPullback_zero_rename f⟩
  obtain ⟨F, hF, hFf⟩ := (Ideal.mem_map_iff_of_surjective (chartPullback 0).toRingHom hsurj).mp hf
  refine ⟨F.totalDegree, chartHomogenize (MvPolynomial.X 0) F.totalDegree F,
    chartHomogenize_mem I hI F hF _,
    chartHomogenize_homogeneous _ _ (MvPolynomial.isHomogeneous_X ℂ 0), ?_⟩
  exact (chartHomogenize_chartPullback F _ le_rfl).trans hFf
theorem chart_homogeneous_sum_coeff {n D : ℕ} (F : Poly (n+1))
    (hF : F.IsHomogeneous D) :
    chartPullback 0 F = ∑ i ∈ Finset.range (D+1), (MvPolynomial.finSuccEquiv ℂ n F).coeff i := by
  have hdeg : (MvPolynomial.finSuccEquiv ℂ n F).natDegree ≤ D := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (MvPolynomial.degreeOf_le_totalDegree F 0).trans hF.totalDegree_le
  rw [chartPullback_zero_eq_eval, Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg))
  intro i hi hnot
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
    have hh := Finset.mem_range.not.mp hnot
    omega)
theorem chart_homogeneous_component {n D : ℕ} (F : Poly (n+1))
    (hF : F.IsHomogeneous D) (d : ℕ) (hd : d ≤ D) :
    MvPolynomial.homogeneousComponent d (chartPullback 0 F) =
      (MvPolynomial.finSuccEquiv ℂ n F).coeff (D-d) := by
  rw [chart_homogeneous_sum_coeff F hF, map_sum]
  rw [Finset.sum_eq_single (D-d)]
  · apply MvPolynomial.homogeneousComponent_eq_self
    exact hF.finSuccEquiv_coeff_isHomogeneous (D-d) d (Nat.sub_add_cancel hd)
  · intro i hi hne
    have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hhom := hF.finSuccEquiv_coeff_isHomogeneous i (D-i) (Nat.add_sub_of_le hiD)
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hhom)]
    exact if_neg (by omega)
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim
theorem chart_homogeneous_component_above {n D : ℕ} (F : Poly (n+1))
    (hF : F.IsHomogeneous D) (d : ℕ) (hd : D < d) :
    MvPolynomial.homogeneousComponent d (chartPullback 0 F) = 0 := by
  rw [chart_homogeneous_sum_coeff F hF, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hhom := hF.finSuccEquiv_coeff_isHomogeneous i (D-i) (Nat.add_sub_of_le hiD)
  rw [MvPolynomial.homogeneousComponent_of_mem
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hhom)]
  exact if_neg (by omega)
theorem chart_low_components_zero {n j d : ℕ} (F : Poly (n+1))
    (hF : F.IsHomogeneous (j+d)) (hdeg : (MvPolynomial.finSuccEquiv ℂ n F).degree ≤ j) :
    ∀ i < d, MvPolynomial.homogeneousComponent i (chartPullback 0 F) = 0 := by
  intro i hi
  rw [chart_homogeneous_component F hF i (by omega)]
  exact Polynomial.coeff_eq_zero_of_degree_lt
    (hdeg.trans_lt (by exact_mod_cast (show j < j+d-i by omega)))
theorem initial_component_mem_stable {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (f : Poly n) (hf : f ∈ I.map (chartPullback 0).toRingHom) (d : ℕ)
    (hlow : ∀ i < d, MvPolynomial.homogeneousComponent i f = 0) :
    MvPolynomial.homogeneousComponent d f ∈ stableElimination I := by
  obtain ⟨D, F, hFI, hF, hchart⟩ := chart_ideal_homogeneous_lift I hI f hf
  by_cases hd : d ≤ D
  · have hdeg : (MvPolynomial.finSuccEquiv ℂ n F).degree ≤ D-d := by
      apply (Polynomial.degree_le_iff_coeff_zero _ _).mpr
      intro i hi
      have hgt : D-d < i := by exact_mod_cast hi
      by_cases hiD : i ≤ D
      · have hcomp := chart_homogeneous_component F hF (D-i) (Nat.sub_le D i)
        rw [Nat.sub_sub_self hiD, hchart] at hcomp
        exact hcomp.symm.trans (hlow (D-i) (by omega))
      · have hfull : F ∈ homogeneousBound n D (D : WithBot ℕ) := by
          rw [homogeneousBound_full, MvPolynomial.mem_homogeneousSubmodule]
          exact hF
        exact Polynomial.coeff_eq_zero_of_degree_lt
          ((mem_homogeneousBound.mp hfull).2.trans_lt (by exact_mod_cast (show D < i by omega)))
    apply partialElimination_le_stable I (D-d)
    apply (mem_partialElimination_iff I (D-d) _).mpr
    exact ⟨F, hFI, hdeg, (chart_homogeneous_component F hF d hd).symm.trans
      (congrArg (MvPolynomial.homogeneousComponent d) hchart)⟩
  · rw [← hchart, chart_homogeneous_component_above F hF d (by omega)]
    exact (stableElimination I).zero_mem
theorem stable_component_lift {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (s : ℕ) (hs : partialElimination I s = stableElimination I)
    (d : ℕ) (f : Poly n) (hf : f ∈ stableElimination I) (hhom : f.IsHomogeneous d) :
    ∃ F ∈ I, F.IsHomogeneous (s+d) ∧
      MvPolynomial.homogeneousComponent d (chartPullback 0 F) = f ∧
      ∀ i < d, MvPolynomial.homogeneousComponent i (chartPullback 0 F) = 0 := by
  have hf' : f ∈ partialElimination I s := by rwa [hs]
  obtain ⟨F, hFI, hF, hdeg, hcoeff⟩ := homogeneous_partialElimination_witness I hI s d f hf' hhom
  refine ⟨F, hFI, hF, ?_, chart_low_components_zero F hF hdeg⟩
  rw [chart_homogeneous_component F hF d (by omega), Nat.add_sub_cancel, hcoeff]
theorem mem_vars_pow_iff_components {n : ℕ} (f : Poly n) (t : ℕ) :
    f ∈ MvPolynomial.idealOfVars (Fin n) ℂ ^ t ↔
      ∀ d < t, MvPolynomial.homogeneousComponent d f = 0 := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro hf d hd
    ext a
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases ha : a.degree = d
    · rw [ite_eq_left ha, hf a (by omega)]
      rfl
    · rw [ite_eq_right ha]
      rfl
  · intro hf a ha
    have hcoeff := congrArg (fun p : Poly n => p.coeff a) (hf a.degree ha)
    simpa only [MvPolynomial.coeff_homogeneousComponent, ite_true,
      MvPolynomial.coeff_zero, Finsupp.zero_apply] using hcoeff
theorem raise_homogeneous_chart {n e D : ℕ} (F : Poly (n+1))
    (hF : F.IsHomogeneous e) (he : e ≤ D) :
    (MvPolynomial.X 0 ^ (D-e) * F).IsHomogeneous D ∧
      chartPullback 0 (MvPolynomial.X 0 ^ (D-e) * F) = chartPullback 0 F := by
  constructor
  · simpa only [Nat.one_mul, Nat.sub_add_cancel he] using
      ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin (n+1))).pow (D-e)).mul hF
  · have hx : chartPullback (0 : Fin (n+1)) (MvPolynomial.X 0) = 1 := by simp [chartPullback]
    simp only [map_mul, map_pow, hx, one_pow, one_mul]
theorem chart_jet_homogeneous_lift {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (s : ℕ) (hs : partialElimination I s = stableElimination I) (D : ℕ) :
    ∀ t : ℕ, s+t ≤ D → ∀ f : Poly n, f ∈ I.map (chartPullback 0).toRingHom →
      ∃ F ∈ I, F.IsHomogeneous D ∧
        ∀ i ≤ t, MvPolynomial.homogeneousComponent i (chartPullback 0 F) =
          MvPolynomial.homogeneousComponent i f := by
  intro t
  induction t with
  | zero =>
    intro hD f hf
    have hinit := initial_component_mem_stable I hI f hf 0 (by intro i hi; omega)
    obtain ⟨G, hGI, hG, hcomp, hlow⟩ := stable_component_lift I hI s hs 0
      (MvPolynomial.homogeneousComponent 0 f) hinit
      (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
    have hraise := raise_homogeneous_chart G hG hD
    refine ⟨MvPolynomial.X 0 ^ (D-(s+0)) * G, I.mul_mem_left _ hGI,
      hraise.1, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0, hraise.2, hcomp]
  | succ t ih =>
    intro hD f hf
    obtain ⟨F, hFI, hF, hprev⟩ := ih (by omega) f hf
    let g := f-chartPullback 0 F
    have hg : g ∈ I.map (chartPullback 0).toRingHom :=
      (I.map (chartPullback 0).toRingHom).sub_mem hf (Ideal.mem_map_of_mem _ hFI)
    have hglow : ∀ i < t+1, MvPolynomial.homogeneousComponent i g = 0 := by
      intro i hi
      change MvPolynomial.homogeneousComponent i (f-chartPullback 0 F) = 0
      rw [map_sub, hprev i (by omega), sub_self]
    have hinit := initial_component_mem_stable I hI g hg (t+1) hglow
    obtain ⟨G, hGI, hG, hcomp, hlow⟩ := stable_component_lift I hI s hs (t+1)
      (MvPolynomial.homogeneousComponent (t+1) g) hinit
      (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
    have hraise := raise_homogeneous_chart G hG hD
    refine ⟨F + MvPolynomial.X 0 ^ (D-(s+(t+1))) * G,
      I.add_mem hFI (I.mul_mem_left _ hGI), hF.add hraise.1, ?_⟩
    intro i hi
    rw [map_add, hraise.2, map_add]
    by_cases hit : i ≤ t
    · rw [hlow i (by omega), add_zero, hprev i hit]
    · have hieq : i = t+1 := by omega
      rw [hieq, hcomp]
      change MvPolynomial.homogeneousComponent (t+1) (chartPullback 0 F) +
        MvPolynomial.homogeneousComponent (t+1) (f-chartPullback 0 F) =
          MvPolynomial.homogeneousComponent (t+1) f
      rw [map_sub]
      ring
theorem chart_mem_vars_pow_iff_xDegree {n D : ℕ} (F : Poly (n+1))
    (hF : F.IsHomogeneous D) (t : ℕ) (ht : t ≤ D) :
    chartPullback 0 F ∈ MvPolynomial.idealOfVars (Fin n) ℂ ^ t ↔
      (MvPolynomial.finSuccEquiv ℂ n F).degree ≤ D-t := by
  rw [mem_vars_pow_iff_components]
  constructor
  · intro hlow
    apply (Polynomial.degree_le_iff_coeff_zero _ _).mpr
    intro i hi
    have hgt : D-t < i := by exact_mod_cast hi
    by_cases hiD : i ≤ D
    · have hc := chart_homogeneous_component F hF (D-i) (Nat.sub_le D i)
      rw [Nat.sub_sub_self hiD] at hc
      exact hc.symm.trans (hlow (D-i) (by omega))
    · have hfull : F ∈ homogeneousBound n D (D : WithBot ℕ) := by
        rw [homogeneousBound_full, MvPolynomial.mem_homogeneousSubmodule]
        exact hF
      exact Polynomial.coeff_eq_zero_of_degree_lt
        ((mem_homogeneousBound.mp hfull).2.trans_lt (by exact_mod_cast (show D < i by omega)))
  · intro hdeg i hi
    rw [chart_homogeneous_component F hF i (by omega)]
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (hdeg.trans_lt (by exact_mod_cast (show D-t < D-i by omega)))
theorem chartPullback_centerLift {n : ℕ} (j : ℕ) (f : Poly n) :
    chartPullback 0 (centerLift j f) = f := by
  have hx : chartPullback (0 : Fin (n+1)) (MvPolynomial.X 0) = 1 := by simp [chartPullback]
  simp only [centerLift, map_mul, map_pow, hx, one_pow,
    chartPullback_zero_rename, one_mul]
theorem chart_jet_section_surjective {n D t : ℕ} (J : Ideal (Poly n)) (ht : t ≤ D) :
    Function.Surjective (fun F : MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ D =>
      Ideal.Quotient.mk (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))
        (chartPullback 0 F.val)) := by
  intro z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  let F : Poly (n+1) := ∑ a ∈ f.support,
    if a.degree ≤ t then centerLift (D-a.degree) (MvPolynomial.monomial a (f.coeff a)) else 0
  have hF : F.IsHomogeneous D := by
    apply MvPolynomial.IsHomogeneous.sum
    intro a ha
    by_cases hat : a.degree ≤ t
    · rw [ite_eq_left hat]
      have haD : a.degree ≤ D := hat.trans ht
      have hmono : (MvPolynomial.monomial a (f.coeff a) : Poly n).IsHomogeneous a.degree := by
        apply MvPolynomial.isHomogeneous_monomial
        simp [Finsupp.degree_eq_weight_one]
      simpa only [Nat.sub_add_cancel haD] using centerLift_homogeneous (D-a.degree)
        (MvPolynomial.monomial a (f.coeff a)) hmono
    · rw [ite_eq_right hat]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  refine ⟨⟨F, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hF⟩, ?_⟩
  change Ideal.Quotient.mk (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))
    (chartPullback 0 F) = _
  dsimp only [F]
  simp only [map_sum]
  conv_rhs => rw [← f.support_sum_monomial_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hat : a.degree ≤ t
  · rw [ite_eq_left hat, chartPullback_centerLift]
  · rw [ite_eq_right hat, map_zero, map_zero]
    symm
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (le_sup_right : MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1) ≤
      J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))
    exact (MvPolynomial.monomial_mem_pow_idealOfVars_iff (t+1) a
      (Finsupp.mem_support_iff.mp ha)).mpr (by omega)
def chartJetMap {n : ℕ} (J : Ideal (Poly n)) (t : ℕ) :
    Poly (n+1) →ₗ[ℂ] (Poly n ⧸ (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) :=
  (Ideal.Quotient.mkₐ ℂ (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))).toLinearMap.comp
    (chartPullback 0).toLinearMap
theorem chart_jet_section_kernel {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (s : ℕ) (hs : partialElimination I s = stableElimination I) (D t : ℕ)
    (hD : s+t+1 ≤ D) :
    MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ D ⊓
      LinearMap.ker (chartJetMap (I.map (chartPullback 0).toRingHom) t) =
      homogeneousBound n D ((D-(t+1) : ℕ) : WithBot ℕ) ⊔
        (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ D ⊓ I.restrictScalars ℂ) := by
  ext F
  constructor
  · rintro ⟨hF, hker⟩
    have hFhom := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hF
    have hmem : chartPullback 0 F ∈ I.map (chartPullback 0).toRingHom ⊔
        MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1) := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact LinearMap.mem_ker.mp hker
    obtain ⟨g, hg, h, hh, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨G, hGI, hGhom, hjet⟩ := chart_jet_homogeneous_lift I hI s hs D t
      (by omega) g hg
    have hres : chartPullback 0 (F-G) ∈ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1) := by
      rw [mem_vars_pow_iff_components]
      intro i hi
      rw [map_sub, map_sub, ← hsum, map_add,
        (mem_vars_pow_iff_components h (t+1)).mp hh i hi, add_zero,
        hjet i (by omega), sub_self]
    have hbound : F-G ∈ homogeneousBound n D ((D-(t+1) : ℕ) : WithBot ℕ) := by
      apply mem_homogeneousBound.mpr
      exact ⟨hFhom.sub hGhom, (chart_mem_vars_pow_iff_xDegree (F-G)
        (hFhom.sub hGhom) (t+1) (by omega)).mp hres⟩
    apply Submodule.mem_sup.mpr
    exact ⟨F-G, hbound, G, ⟨hGhom, hGI⟩, sub_add_cancel F G⟩
  · intro hF
    obtain ⟨B, hB, C, ⟨hChom, hCI⟩, hsum⟩ := Submodule.mem_sup.mp hF
    rw [← hsum]
    refine ⟨?_, ?_⟩
    · exact (mem_homogeneousBound.mp hB).1.add hChom
    · apply LinearMap.mem_ker.mpr
      change Ideal.Quotient.mk (I.map (chartPullback 0).toRingHom ⊔
        MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1)) (chartPullback 0 (B+C)) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [map_add]
      apply Ideal.add_mem
      · apply (le_sup_right : MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1) ≤
          I.map (chartPullback 0).toRingHom ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))
        exact (chart_mem_vars_pow_iff_xDegree B (mem_homogeneousBound.mp hB).1
          (t+1) (by omega)).mpr (mem_homogeneousBound.mp hB).2
      · exact (le_sup_left : I.map (chartPullback 0).toRingHom ≤
          I.map (chartPullback 0).toRingHom ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))
          (Ideal.mem_map_of_mem _ hCI)
theorem hilbert_eq_quotientBound_add_jets {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (s : ℕ) (hs : partialElimination I s = stableElimination I) (D t : ℕ)
    (hD : s+t+1 ≤ D) :
    Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection I D) =
      Module.finrank ℂ (quotientBound I D ((D-(t+1) : ℕ) : WithBot ℕ)) +
        Module.finrank ℂ (Poly n ⧸ (I.map (chartPullback 0).toRingHom ⊔
          MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) := by
  let H := MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ D
  let B := homogeneousBound n D ((D-(t+1) : ℕ) : WithBot ℕ)
  let C := H ⊓ I.restrictScalars ℂ
  let W := B ⊓ I.restrictScalars ℂ
  let J := I.map (chartPullback 0).toRingHom
  let q := chartJetMap J t
  letI : Module.Finite ℂ C := Module.Finite.of_injective
    (Submodule.inclusion (show C ≤ H from inf_le_left)) (Submodule.inclusion_injective _)
  have hB : B ≤ H := inf_le_left
  have hmap : H.map q = ⊤ := by
    apply eq_top_iff.mpr
    intro z hz
    obtain ⟨F, hFz⟩ := chart_jet_section_surjective J (show t ≤ D by omega) z
    exact Submodule.mem_map.mpr ⟨F, F.property, hFz⟩
  have hker : H ⊓ LinearMap.ker q = B ⊔ C := chart_jet_section_kernel I hI s hs D t hD
  have hjet := finrank_map_add_finrank_inf_ker H q
  have hmapdim := congrArg (fun A : Submodule ℂ
      (Poly n ⧸ (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) => Module.finrank ℂ A) hmap
  have hkerdim := congrArg (fun A : Submodule ℂ (Poly (n+1)) => Module.finrank ℂ A) hker
  rw [hmapdim, hkerdim, finrank_top] at hjet
  have hHC := quotientSection_finrank_add I D
  have hBW := quotientBound_finrank_add I D ((D-(t+1) : ℕ) : WithBot ℕ)
  have hBC := B.finrank_sup_add_finrank_inf_eq C
  have hBCinf : B ⊓ C = W := by
    change B ⊓ (H ⊓ I.restrictScalars ℂ) = B ⊓ I.restrictScalars ℂ
    rw [← inf_assoc, inf_eq_left.mpr hB]
  have hBCinfdim := congrArg (fun A : Submodule ℂ (Poly (n+1)) => Module.finrank ℂ A) hBCinf
  rw [hBCinfdim] at hBC
  have heq : Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection I D) +
      (Module.finrank ℂ C + Module.finrank ℂ W) =
      (Module.finrank ℂ (quotientBound I D ((D-(t+1) : ℕ) : WithBot ℕ)) +
        Module.finrank ℂ (Poly n ⧸ (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1)))) +
      (Module.finrank ℂ C + Module.finrank ℂ W) := by
    calc
      _ = (Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection I D) +
          Module.finrank ℂ C) + Module.finrank ℂ W := by ac_rfl
      _ = Module.finrank ℂ H + Module.finrank ℂ W := congrArg (fun a : ℕ => a+Module.finrank ℂ W) hHC
      _ = (Module.finrank ℂ (Poly n ⧸ (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) +
          Module.finrank ℂ ↥(B ⊔ C)) + Module.finrank ℂ W :=
        congrArg (fun a : ℕ => a+Module.finrank ℂ W) hjet.symm
      _ = Module.finrank ℂ (Poly n ⧸ (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) +
          (Module.finrank ℂ ↥(B ⊔ C) + Module.finrank ℂ W) := by ac_rfl
      _ = Module.finrank ℂ (Poly n ⧸ (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) +
          (Module.finrank ℂ B + Module.finrank ℂ C) :=
        congrArg (fun a : ℕ => Module.finrank ℂ
          (Poly n ⧸ (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) + a) hBC
      _ = Module.finrank ℂ (Poly n ⧸ (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) +
          ((Module.finrank ℂ (quotientBound I D ((D-(t+1) : ℕ) : WithBot ℕ)) +
            Module.finrank ℂ W) + Module.finrank ℂ C) :=
        congrArg (fun a : ℕ => Module.finrank ℂ
          (Poly n ⧸ (J ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) +
          (a+Module.finrank ℂ C)) hBW.symm
      _ = _ := by ac_rfl
  exact Nat.add_right_cancel heq
theorem partialElimination_eq_stable_of_ge {n : ℕ} (I : Ideal (Poly (n+1)))
    (s : ℕ) (hs : partialElimination I s = stableElimination I) (i : ℕ) (hi : s ≤ i) :
    partialElimination I i = stableElimination I := by
  apply le_antisymm (partialElimination_le_stable I i)
  rw [← hs]
  exact partialElimination_mono I hi
theorem stableElimination_cumulative_eq_jets {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ))
    (s : ℕ) (hs : partialElimination I s = stableElimination I) (t : ℕ) :
    Module.finrank ℂ (Poly n ⧸ (I.map (chartPullback 0).toRingHom ⊔
      MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) =
      ∑ i ∈ Finset.range (t+1), Module.finrank ℂ
        (OAI.PiExponentJets.W64.quotientSection (stableElimination I) i) := by
  let D := s+t+1
  have hsrc := hilbert_stableElimination I hI (s+1)
    (fun i hi => partialElimination_eq_stable_of_ge I s hs i (by omega)) D (by omega)
  have htail : D-(s+1)+1 = t+1 := by omega
  rw [htail] at hsrc
  have hbound := quotientBound_finrank_sum I hI D s (by omega)
  have hglobal : Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection I D) =
      Module.finrank ℂ (quotientBound I D (s : WithBot ℕ)) +
      ∑ i ∈ Finset.range (t+1), Module.finrank ℂ
        (OAI.PiExponentJets.W64.quotientSection (stableElimination I) i) := by
    exact hsrc.trans (congrArg (fun a : ℕ => a + ∑ i ∈ Finset.range (t+1),
      Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection (stableElimination I) i)) hbound.symm)
  have hjet := hilbert_eq_quotientBound_add_jets I hI s hs D t (by omega)
  have hindex : ((D-(t+1) : ℕ) : WithBot ℕ) = (s : WithBot ℕ) := by
    congr 1
    omega
  have hindexdim := congrArg (fun j : WithBot ℕ => Module.finrank ℂ (quotientBound I D j)) hindex
  rw [hindexdim] at hjet
  exact Nat.add_left_cancel (hjet.symm.trans hglobal)
def pointIdealJetEquiv {n : ℕ} (p : Point n) (t : ℕ) (K : Ideal (Poly n)) :
    (Poly n ⧸ (pointIdeal p ^ t ⊔ K)) ≃ₐ[ℂ]
      (PointLocalRing p ⧸ (IsLocalRing.maximalIdeal (PointLocalRing p) ^ t ⊔
        K.map (algebraMap (Poly n) (PointLocalRing p)))) := by
  let I := pointIdeal p ^ t
  let J := IsLocalRing.maximalIdeal (PointLocalRing p) ^ t
  let e : (Poly n ⧸ I) ≃ₐ[ℂ] (PointLocalRing p ⧸ J) :=
    (IsLocalization.AtPrime.equivQuotMaximalIdealPow (pointIdeal p) (PointLocalRing p) t).restrictScalars ℂ
  letI : CommRing (PointLocalRing p ⧸ J) :=
    { __ := (inferInstance : Ring (PointLocalRing p ⧸ J)),
      mul_comm := fun a b => mul_comm a b }
  let K' := K.map (algebraMap (Poly n) (PointLocalRing p))
  have hmaps : K'.map (Ideal.Quotient.mk J) = (K.map (Ideal.Quotient.mk I)).map e.toRingHom := by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
  let eq : ((Poly n ⧸ I) ⧸ K.map (Ideal.Quotient.mk I)) ≃ₐ[ℂ]
      ((PointLocalRing p ⧸ J) ⧸ K'.map (Ideal.Quotient.mk J)) :=
    Ideal.quotientEquivAlg _ _ e hmaps
  let e₁ := DoubleQuot.quotQuotEquivQuotSupₐ ℂ I K
  let e₂ := DoubleQuot.quotQuotEquivQuotSupₐ ℂ J K'
  exact e₁.symm.trans (eq.trans e₂)
theorem localLength_origin_jet_eq_finrank {n : ℕ} (K : Ideal (Poly n)) (t : ℕ) :
    localLengthAt (K ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1)) (0 : Point n) =
      (Module.finrank ℂ (Poly n ⧸ (K ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) : ℕ∞) := by
  let J := IsLocalRing.maximalIdeal (PointLocalRing (0 : Point n)) ^ (t+1)
  let K' := K.map (algebraMap (Poly n) (PointLocalRing (0 : Point n)))
  let e : (Poly n ⧸ (K ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) ≃ₐ[ℂ]
      (PointLocalRing (0 : Point n) ⧸ (K' ⊔ J)) := by
    have e₀ := pointIdealJetEquiv (0 : Point n) (t+1) K
    have hsource : K ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1) =
        pointIdeal (0 : Point n) ^ (t+1) ⊔ K := by rw [pointIdeal_origin_eq_vars]; exact sup_comm _ _
    exact (Ideal.quotientEquivAlgOfEq ℂ hsource).trans
      (e₀.trans (Ideal.quotientEquivAlgOfEq ℂ (sup_comm _ _)))
  let H := MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ t
  let q := (chartJetMap K t).domRestrict H
  letI : Module.Finite ℂ (Poly n ⧸ (K ⊔ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1))) :=
    Module.Finite.of_surjective q (chart_jet_section_surjective K le_rfl)
  letI : Module.Finite ℂ (PointLocalRing (0 : Point n) ⧸ (K' ⊔ J)) := e.toLinearEquiv.finiteDimensional
  have hvars : (MvPolynomial.idealOfVars (Fin n) ℂ).map
      (algebraMap (Poly n) (PointLocalRing (0 : Point n))) =
        IsLocalRing.maximalIdeal (PointLocalRing (0 : Point n)) := by
    rw [← pointIdeal_origin_eq_vars, IsLocalization.AtPrime.map_eq_maximalIdeal]
  unfold localLengthAt localizedIdeal
  rw [Ideal.map_sup, Ideal.map_pow, hvars,
    point_local_length_eq_complex_length (0 : Point n), Module.length_eq_finrank]
  exact congrArg (fun a : ℕ => (a : ℕ∞)) e.toLinearEquiv.finrank_eq.symm
theorem affineChart_localHilbert {n : ℕ} (X : ProjectiveVariety (n+1))
    (s : ℕ) (hs : partialElimination X.ideal s = stableElimination X.ideal) (t : ℕ) :
    (X.affineChart 0).localHilbert (0 : Point n) t =
      ((∑ i ∈ Finset.range (t+1), Module.finrank ℂ
        (OAI.PiExponentJets.W64.quotientSection (stableElimination X.ideal) i)) : ℕ∞) := by
  unfold AffineVariety.localHilbert
  rw [affineChart_ideal_exact, pointIdeal_origin_eq_vars,
    localLength_origin_jet_eq_finrank,
    stableElimination_cumulative_eq_jets X.ideal X.isHomogeneous s hs]
  simp only [Nat.cast_sum]
theorem chartHomogenize_rename {n D : ℕ} (f : Poly n) (hf : f.totalDegree ≤ D) :
    chartPullback 0 (chartHomogenize (MvPolynomial.X (0 : Fin (n+1))) D
      (MvPolynomial.rename Fin.succ f)) = f := by
  simp only [chartHomogenize, map_sum, map_mul, map_pow]
  have hX0 : chartPullback (0 : Fin (n+1)) (MvPolynomial.X 0) = 1 := by
    simp [chartPullback]
  rw [hX0]
  simp only [one_pow, one_mul]
  rw [← map_sum, chart_components_sum _
    ((MvPolynomial.totalDegree_rename_le _ _).trans hf), chartPullback_zero_rename]
theorem homogeneous_chart_mem_iff {n D : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (h0 : MvPolynomial.X (0 : Fin (n+1)) ∉ X.ideal)
    (F : Poly (n+1)) (hF : F.IsHomogeneous D) :
    chartPullback 0 F ∈ (X.affineChart 0).ideal ↔ F ∈ X.ideal := by
  constructor
  · intro hf
    apply (homogeneous_mem_linearSlice_iff X hX (MvPolynomial.X 0) F
      (MvPolynomial.isHomogeneous_X ℂ 0) h0 hF).mp
    rw [← AffineVariety.vanishingIdeal_points]
    intro x hx
    obtain ⟨hxcone, hx0⟩ := (linearSlice_points X (MvPolynomial.X 0) x).mp hx
    have hx0' : x 0 = 1 := by simpa using hx0
    have hc := chart_points_from_cone X 0 x hxcone hx0'
    have hz := hc (chartPullback 0 F) hf
    have hins : Fin.insertNth (0 : Fin (n+1)) (1 : ℂ)
        (fun j => x ((0 : Fin (n+1)).succAbove j)) = x := by
      ext j
      cases j using Fin.cases <;> simp [hx0']
    simpa only [MvPolynomial.aeval_eq_eval, chartPullback_eval, hins] using hz
  · intro hf
    rw [affineChart_ideal_exact]
    exact Ideal.mem_map_of_mem (chartPullback 0).toRingHom hf
theorem affineChart_hilbert {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (h0 : MvPolynomial.X (0 : Fin (n+1)) ∉ X.ideal) (D : ℕ) :
    (X.affineChart 0).hilbert D = X.hilbert D := by
  let A := X.affineChart 0
  let Q : (Poly (n+1) ⧸ X.ideal) →ₐ[ℂ] (Poly n ⧸ A.ideal) :=
    Ideal.Quotient.liftₐ X.ideal ((Ideal.Quotient.mkₐ ℂ A.ideal).comp (chartPullback 0))
      (by intro f hf; apply Ideal.Quotient.eq_zero_iff_mem.mpr
          rw [affineChart_ideal_exact]; exact Ideal.mem_map_of_mem _ hf)
  let e : X.restrictionSpace D →ₗ[ℂ] A.restrictionSpace D :=
    { toFun := fun x => ⟨Q x.val, by
        obtain ⟨f, hf, hfx⟩ := Submodule.mem_map.mp x.property
        apply Submodule.mem_map.mpr
        refine ⟨chartPullback 0 f, OAI.QuarticPowerFree.mem_totalSpace.mpr ?_, ?_⟩
        · exact (OAI.QuarticPowerFree.totalDegree_linear_substitute_le
            (Fin.insertNth 0 (MvPolynomial.C 1) MvPolynomial.X) (by
              intro j
              cases j using Fin.cases <;> simp) f).trans hf.totalDegree_le
        · change Ideal.Quotient.mk A.ideal (chartPullback 0 f) = Q x.val
          change Ideal.Quotient.mk X.ideal f = x.val at hfx
          rw [← hfx]
          rfl⟩
      map_add' x y := Subtype.ext (Q.map_add _ _)
      map_smul' c x := Subtype.ext (Q.toLinearMap.map_smul c _) }
  have hzero (x : X.restrictionSpace D) (hx : e x = 0) : x = 0 := by
    obtain ⟨f, hf, hfx⟩ := Submodule.mem_map.mp x.property
    change Ideal.Quotient.mk X.ideal f = x.val at hfx
    have hq : Q x.val = 0 := congrArg Subtype.val hx
    rw [← hfx] at hq
    have hfA : chartPullback 0 f ∈ A.ideal := Ideal.Quotient.eq_zero_iff_mem.mp hq
    have hfX := (homogeneous_chart_mem_iff X hX h0 f hf).mp hfA
    apply Subtype.ext
    rw [← hfx]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfX
  have hinj : Function.Injective e := by
    intro x y hxy
    exact sub_eq_zero.mp (hzero (x-y) (by rw [map_sub, hxy, sub_self]))
  have hsurj : Function.Surjective e := by
    intro y
    obtain ⟨f, hf, hfy⟩ := Submodule.mem_map.mp y.property
    let g := chartHomogenize (MvPolynomial.X (0 : Fin (n+1))) D
      (MvPolynomial.rename Fin.succ f)
    have hg : g.IsHomogeneous D :=
      chartHomogenize_homogeneous _ _ (MvPolynomial.isHomogeneous_X ℂ 0)
    have hgf : chartPullback 0 g = f := by
      simp only [g, chartHomogenize, map_sum, map_mul, map_pow]
      have hX0 : chartPullback (0 : Fin (n+1)) (MvPolynomial.X 0) = 1 := by
        simp [chartPullback]
      rw [hX0]
      simp only [one_pow, one_mul]
      rw [← map_sum, chart_components_sum _
        ((MvPolynomial.totalDegree_rename_le _ _).trans
          (OAI.QuarticPowerFree.mem_totalSpace.mp hf)), chartPullback_zero_rename]
    refine ⟨⟨Ideal.Quotient.mk X.ideal g, Submodule.mem_map.mpr ⟨g, hg, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change Ideal.Quotient.mk A.ideal (chartPullback 0 g) = y.val
    rw [hgf]
    exact hfy
  exact (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).finrank_eq.symm
theorem affineChart_hilbertPolynomial {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (h0 : MvPolynomial.X (0 : Fin (n+1)) ∉ X.ideal) :
    (X.affineChart 0).hilbertPolynomial = X.hilbertPolynomial := by
  apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
  obtain ⟨N, hN⟩ := X.hilbert_eventually
  filter_upwards [(X.affineChart 0).hilbert_eventually,
    Filter.eventually_gt_atTop N] with D hA hD
  exact hA.symm.trans ((congrArg (fun a : ℕ => (a : ℚ))
    (affineChart_hilbert X hX h0 D)).trans (hN D hD))
theorem affineChart_dimension {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (h0 : MvPolynomial.X (0 : Fin (n+1)) ∉ X.ideal) :
    (X.affineChart 0).dimension = X.dimension := by
  change (X.affineChart 0).hilbertPolynomial.natDegree = X.hilbertPolynomial.natDegree
  rw [affineChart_hilbertPolynomial X hX h0]
theorem affineChart_irreducible {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (h0 : MvPolynomial.X (0 : Fin (n+1)) ∉ X.ideal) :
    (X.affineChart 0).IsIrreducible := by
  have hmem (f : Poly n) : f ∈ (X.affineChart 0).ideal ↔
      MvPolynomial.rename Fin.succ f ∈
        (projectiveLinearSlice X (MvPolynomial.X 0)).ideal := by
    rw [chartHomogenize_mem_iff X hX (MvPolynomial.X 0) _
      (MvPolynomial.isHomogeneous_X ℂ 0) h0
      (MvPolynomial.totalDegree_rename_le Fin.succ f),
      ← homogeneous_chart_mem_iff X hX h0 _
        (chartHomogenize_homogeneous _ _ (MvPolynomial.isHomogeneous_X ℂ 0)),
      chartHomogenize_rename f le_rfl]
  have heq : (X.affineChart 0).ideal =
      (projectiveLinearSlice X (MvPolynomial.X 0)).ideal.comap
        (MvPolynomial.rename Fin.succ).toRingHom := by
    ext f
    exact hmem f
  rw [AffineVariety.IsIrreducible, heq]
  letI : (projectiveLinearSlice X (MvPolynomial.X 0)).ideal.IsPrime :=
    linearSlice_irreducible X hX (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0) h0
  infer_instance
theorem localHilbertPolynomial_zero_off {n : ℕ} (A : AffineVariety n)
    (x : Point n) (hx : x ∉ A.points) : A.localHilbertPolynomial x = 0 := by
  apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
  obtain ⟨N, hN⟩ := (A.localHilbert_eventually_polynomial x).choose_spec.2
  filter_upwards [Filter.eventually_atTop.mpr ⟨N, hN⟩] with t ht
  obtain ⟨a, ha, he⟩ := ht
  rw [localHilbert_zero_off A x hx t] at ha
  have ha0 : a = 0 := by exact_mod_cast ha.symm
  change (A.localHilbertPolynomial x).eval (t : ℚ) = _ at he
  simpa [ha0] using he
theorem affineChart_origin_local_degree_le {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) :
    ((X.affineChart 0).localHilbertPolynomial (0 : Point n)).natDegree ≤ X.dimension := by
  by_cases hx : (0 : Point n) ∈ (X.affineChart 0).points
  · have h0 : MvPolynomial.X (0 : Fin (n+1)) ∉ X.ideal := by
      intro hf
      have hg : chartPullback 0 (MvPolynomial.X 0) ∈ (X.affineChart 0).ideal := by
        rw [affineChart_ideal_exact]
        exact Ideal.mem_map_of_mem _ hf
      have hz := hx _ hg
      simpa [chartPullback] using hz
    change (X.affineChart 0).localDimension (0 : Point n) ≤ X.dimension
    rw [AffineVariety.localDimension_eq_dimension _ _
      (affineChart_irreducible X hX h0) hx, affineChart_dimension X hX h0]
  · rw [localHilbertPolynomial_zero_off _ _ hx]
    simp
theorem affineChart_origin_multiplicity_coeff {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (k : ℕ) (hdim : X.dimension = k) :
    (X.affineChart 0).multiplicity (0 : Point n) =
      (k.factorial : ℚ) * ((X.affineChart 0).localHilbertPolynomial (0 : Point n)).coeff k := by
  by_cases hx : (0 : Point n) ∈ (X.affineChart 0).points
  · have h0 : MvPolynomial.X (0 : Fin (n+1)) ∉ X.ideal := by
      intro hf
      have hg : chartPullback 0 (MvPolynomial.X 0) ∈ (X.affineChart 0).ideal := by
        rw [affineChart_ideal_exact]
        exact Ideal.mem_map_of_mem _ hf
      have hz := hx _ hg
      simpa [chartPullback] using hz
    have hd := AffineVariety.localDimension_eq_dimension _ _
      (affineChart_irreducible X hX h0) hx
    rw [affineChart_dimension X hX h0, hdim] at hd
    rw [AffineVariety.multiplicity, hd]
  · rw [AffineVariety.multiplicity_eq_zero_off _ _ hx,
      localHilbertPolynomial_zero_off _ _ hx]
    simp
theorem projection_hilbertPolynomial {n : ℕ} (X : ProjectiveVariety (n+1))
    (s : ℕ) (hs : partialElimination X.ideal s = stableElimination X.ideal) :
    X.hilbertPolynomial =
      (∑ i ∈ Finset.range s, OAI.PiExponentJets.W64.shiftHilbertPolynomial
        (OAI.PiExponentJets.W22.actualHP (partialElimination X.ideal i)
          (partialElimination_homogeneous X.ideal X.isHomogeneous i)) i) +
      OAI.PiExponentJets.W64.shiftHilbertPolynomial
        ((X.affineChart 0).localHilbertPolynomial (0 : Point n)) s := by
  let N : ℕ → ℕ := fun i => (OAI.PiExponentJets.W22.actualHP_eventually
    (partialElimination X.ideal i)
    (partialElimination_homogeneous X.ideal X.isHomogeneous i)).choose
  have hN (i d : ℕ) (hd : N i < d) :
      (Module.finrank ℂ (OAI.PiExponentJets.W64.quotientSection
        (partialElimination X.ideal i) d) : ℚ) =
      (OAI.PiExponentJets.W22.actualHP (partialElimination X.ideal i)
        (partialElimination_homogeneous X.ideal X.isHomogeneous i)).eval (d : ℚ) :=
    (OAI.PiExponentJets.W22.actualHP_eventually _ _).choose_spec d hd
  obtain ⟨M, hM⟩ := ((X.affineChart 0).localHilbert_eventually_polynomial
    (0 : Point n)).choose_spec.2
  apply OAI.PiExponentJets.W22.actualHP_unique X.ideal X.isHomogeneous _
    (s + M + (Finset.range s).sup N)
  intro D hD
  have hsD : s ≤ D := by omega
  have hglobal := hilbert_stableElimination X.ideal X.isHomogeneous s
    (fun i hi => partialElimination_eq_stable_of_ge X.ideal s hs i hi) D hsD
  obtain ⟨a, ha, he⟩ := hM (D-s) (by omega)
  rw [affineChart_localHilbert X s hs] at ha
  have ha' : (∑ i ∈ Finset.range (D-s+1), Module.finrank ℂ
      (OAI.PiExponentJets.W64.quotientSection (stableElimination X.ideal) i)) = a := by
    exact_mod_cast ha
  have hglobalQ := congrArg (fun d : ℕ => (d : ℚ)) hglobal
  rw [Nat.cast_add, Nat.cast_sum, ha'] at hglobalQ
  rw [hglobalQ, Polynomial.eval_add, Polynomial.eval_finsetSum,
    OAI.PiExponentJets.W64.shiftHilbertPolynomial_eval _ s D hsD]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hiN : N i ≤ (Finset.range s).sup N := Finset.le_sup hi
    have his : i < s := Finset.mem_range.mp hi
    rw [OAI.PiExponentJets.W64.shiftHilbertPolynomial_eval _ i D (by omega)]
    exact hN i (D-i) (by omega)
  · exact he.symm
theorem projection_multiplicity_decomposition {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (k : ℕ) (hdim : X.dimension = k)
    (himage : (OAI.PiExponentJets.W22.actualHP (partialElimination X.ideal 0)
      (partialElimination_homogeneous X.ideal X.isHomogeneous 0)).natDegree = k)
    (s : ℕ) (hs : partialElimination X.ideal s = stableElimination X.ideal) :
    X.degree = (∑ i ∈ Finset.range s,
      OAI.PiExponentJets.W22.actualMultiplicity (partialElimination X.ideal i)
        (partialElimination_homogeneous X.ideal X.isHomogeneous i) k) +
      (X.affineChart 0).multiplicity (0 : Point n) := by
  have hpartial (i : ℕ) : (OAI.PiExponentJets.W22.actualHP
      (partialElimination X.ideal i)
      (partialElimination_homogeneous X.ideal X.isHomogeneous i)).natDegree ≤ k := by
    rw [← himage]
    exact OAI.PiExponentJets.W22.actualHP_natDegree_antitone
      (partialElimination_homogeneous X.ideal X.isHomogeneous 0)
      (partialElimination_homogeneous X.ideal X.isHomogeneous i)
      (partialElimination_mono X.ideal (Nat.zero_le i))
  have hlocal : ((X.affineChart 0).localHilbertPolynomial (0 : Point n)).natDegree ≤ k := by
    rw [← hdim]
    exact affineChart_origin_local_degree_le X hX
  have hc := congrArg (fun P : Polynomial ℚ => P.coeff k)
    (projection_hilbertPolynomial X s hs)
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff] at hc
  have hc' : X.hilbertPolynomial.coeff k =
      (∑ i ∈ Finset.range s, (OAI.PiExponentJets.W22.actualHP
        (partialElimination X.ideal i)
        (partialElimination_homogeneous X.ideal X.isHomogeneous i)).coeff k) +
      ((X.affineChart 0).localHilbertPolynomial (0 : Point n)).coeff k := by
    simpa only [OAI.PiExponentJets.W64.shiftHilbertPolynomial_top_coeff _ _ k (hpartial _),
      OAI.PiExponentJets.W64.shiftHilbertPolynomial_top_coeff _ _ k hlocal] using hc
  unfold ProjectiveVariety.degree OAI.PiExponentJets.W22.actualMultiplicity
  rw [hdim, hc', add_mul, Finset.sum_mul,
    affineChart_origin_multiplicity_coeff X hX k hdim]
  ring
theorem partialElimination_zero_isPrime {n : ℕ} (I : Ideal (Poly (n+1)))
    (hI : I.IsPrime) : (partialElimination I 0).IsPrime := by
  rw [partialElimination_zero]
  letI := hI
  infer_instance
end PointProjection
end
end TrackA
end DistinctDistances
end

-- DistinctDistances.TrackB.GenericPointFiberSupport
noncomputable section
namespace DistinctDistances.TrackB.B11
noncomputable section
open scoped BigOperators
def dualPoly {n : ℕ} (φ : Module.Dual ℂ (Point n)) : Poly n :=
  ∑ i : Fin n, MvPolynomial.C (φ (Pi.single i 1)) * MvPolynomial.X i
theorem aeval_dualPoly {n : ℕ} (φ : Module.Dual ℂ (Point n)) (x : Point n) :
    MvPolynomial.aeval x (dualPoly φ) = φ x := by
  have hx : x = ∑ i : Fin n, x i • (Pi.single i (1 : ℂ) : Point n) := by
    simpa using ((Pi.basisFun ℂ (Fin n)).sum_repr x).symm
  conv_rhs => rw [hx]
  simp only [dualPoly, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    map_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem zeroLocus_vanishingIdeal_submodule {n : ℕ} (L : Submodule ℂ (Point n)) :
    MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (L : Set (Point n))) = L := by
  apply Set.Subset.antisymm _ (MvPolynomial.zeroLocus_vanishingIdeal_le _)
  intro x hx
  by_contra hnot
  obtain ⟨φ, hφx, hφL⟩ := L.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hf : dualPoly φ ∈ MvPolynomial.vanishingIdeal ℂ (L : Set (Point n)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    rw [aeval_dualPoly]
    have hmem : φ y ∈ L.map φ := ⟨y, hy, rfl⟩
    rw [hφL] at hmem
    simpa using hmem
  have h := (MvPolynomial.mem_zeroLocus_iff.mp hx) _ hf
  rw [aeval_dualPoly] at h
  exact hφx h
theorem linearProjectivePlane_mem_iff {n : ℕ} (L : Submodule ℂ (Point n))
    (p : ProjectivePoint n) :
    p ∈ (linearProjectivePlane L).points ↔ p.rep ∈ L := by
  constructor
  · intro hp
    by_contra hnot
    obtain ⟨φ, hφrep, hφL⟩ := L.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let T : Set (ProjectivePoint n) :=
      {q | ∃ x ∈ L, ∃ hx : x ≠ 0, Projectivization.mk ℂ x hx = q}
    have hf : dualPoly φ ∈ ProjectiveVariety.vanishingIdeal T := by
      apply MvPolynomial.mem_vanishingIdeal_iff.mpr
      rintro w ⟨hw0, x, hxL, hx0, hxw⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ hw0 hx0).mp hxw.symm
      change (c : ℂ) • x = w at hc
      have hφx : φ x = 0 := by
        have hmem : φ x ∈ L.map φ := ⟨x, hxL, rfl⟩
        rw [hφL] at hmem
        simpa using hmem
      rw [aeval_dualPoly, ← hc]
      simp [hφx]
    have hfp := hp p.rep p.rep_nonzero (Projectivization.mk_rep p)
    have h := (MvPolynomial.mem_zeroLocus_iff.mp hfp) _ hf
    rw [aeval_dualPoly] at h
    exact hφrep h
  · intro hp
    apply ProjectiveVariety.subset_closure
    exact ⟨p.rep, hp, p.rep_nonzero, Projectivization.mk_rep p⟩
theorem mk_mem_linearProjectivePlane {n : ℕ} (L : Submodule ℂ (Point n)) (x : Point n)
    (hx : x ≠ 0) : Projectivization.mk ℂ x hx ∈ (linearProjectivePlane L).points ↔ x ∈ L := by
  rw [linearProjectivePlane_mem_iff]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx
  rw [← hc]
  constructor
  · intro h
    have := L.smul_mem ((c⁻¹ : ℂˣ) : ℂ) h
    simpa [smul_smul] using this
  · intro h
    exact L.smul_mem _ h
theorem submodule_parametrization {n : ℕ} (L : Submodule ℂ (Point n)) :
    ∃ φ : Point (Module.finrank ℂ L) →ₗ[ℂ] Point n, Function.Injective φ ∧
      (L : Set (Point n)) = {x | ∃ t, x = 0 + φ t} := by
  let b := Module.finBasis ℂ L
  let φ : Point (Module.finrank ℂ L) →ₗ[ℂ] Point n := L.subtype.comp b.equivFun.symm.toLinearMap
  refine ⟨φ, Subtype.val_injective.comp b.equivFun.symm.injective, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨b.equivFun ⟨x, hx⟩, ?_⟩
    simp [φ]
  · rintro ⟨t, rfl⟩
    rw [zero_add]
    exact (b.equivFun.symm t).2
theorem closure_submodule_points {n : ℕ} (L : Submodule ℂ (Point n)) :
    (AffineVariety.closure (L : Set (Point n))).points = L :=
  zeroLocus_vanishingIdeal_submodule L
theorem closure_submodule_irreducible {n : ℕ} (L : Submodule ℂ (Point n)) :
    (AffineVariety.closure (L : Set (Point n))).IsIrreducible := by
  obtain ⟨φ, _, hset⟩ := submodule_parametrization L
  change (MvPolynomial.vanishingIdeal ℂ (L : Set (Point n))).IsPrime
  rw [hset]
  exact vanishingIdeal_affineLinearImage_prime 0 φ
theorem closure_submodule_dimension {n : ℕ} (L : Submodule ℂ (Point n)) :
    (AffineVariety.closure (L : Set (Point n))).dimension = Module.finrank ℂ L := by
  obtain ⟨φ, hφ, hset⟩ := submodule_parametrization L
  have h := Request.affine_linear_principal_open_dimension 0 φ hφ (1 : Poly n) 0 (by simp)
  have hset' : {x : Point n | ∃ t, x = 0 + φ t ∧ MvPolynomial.aeval x (1 : Poly n) ≠ 0} =
      (L : Set (Point n)) := by
    rw [hset]
    ext x
    simp
  rw [hset'] at h
  exact h
theorem closure_submodule_degree {n : ℕ} (L : Submodule ℂ (Point n)) :
    (AffineVariety.closure (L : Set (Point n))).degree = 1 := by
  apply Request.affine_flat_degree_one _ (closure_submodule_irreducible L)
  refine ⟨L.toAffineSubspace, ?_⟩
  rw [closure_submodule_points]
  rfl
theorem linearProjectivePlane_affineCone {n : ℕ} (L : Submodule ℂ (Point n)) (hL : L ≠ ⊥) :
    (linearProjectivePlane L).affineCone = AffineVariety.closure (L : Set (Point n)) := by
  apply AffineVariety.ext
  change (linearProjectivePlane L).ideal = MvPolynomial.vanishingIdeal ℂ (L : Set (Point n))
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  exact linearProjectivePlane_cone_ideal L ⟨x, hxL, hx0⟩
theorem linearProjectivePlane_points_nonempty {n : ℕ} (L : Submodule ℂ (Point n))
    (hL : L ≠ ⊥) : (linearProjectivePlane L).points.Nonempty := by
  obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  exact ⟨Projectivization.mk ℂ x hx0, (mk_mem_linearProjectivePlane L x hx0).mpr hxL⟩
theorem linearProjectivePlane_irreducible {n : ℕ} (L : Submodule ℂ (Point n)) (hL : L ≠ ⊥) :
    (linearProjectivePlane L).IsIrreducible := by
  have h := closure_submodule_irreducible L
  rw [← linearProjectivePlane_affineCone L hL] at h
  exact h
theorem linearProjectivePlane_dimension {n : ℕ} (L : Submodule ℂ (Point n)) (hL : L ≠ ⊥) :
    (linearProjectivePlane L).dimension + 1 = Module.finrank ℂ L := by
  rw [← ProjectiveVariety.dimension_cone _ (linearProjectivePlane_points_nonempty L hL),
    linearProjectivePlane_affineCone L hL, closure_submodule_dimension]
theorem linearProjectivePlane_degree {n : ℕ} (L : Submodule ℂ (Point n)) (hL : L ≠ ⊥) :
    (linearProjectivePlane L).degree = 1 := by
  rw [← ProjectiveVariety.degree_cone, linearProjectivePlane_affineCone L hL,
    closure_submodule_degree]
def pointVariety {n : ℕ} (p : ProjectivePoint n) : ProjectiveVariety n :=
  linearProjectivePlane (ℂ ∙ p.rep)
theorem span_rep_ne_bot {n : ℕ} (p : ProjectivePoint n) : (ℂ ∙ p.rep) ≠ ⊥ := by
  simpa using p.rep_nonzero
theorem pointVariety_mem_iff {n : ℕ} (p q : ProjectivePoint n) :
    q ∈ (pointVariety p).points ↔ q = p := by
  rw [pointVariety, linearProjectivePlane_mem_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact q.rep_nonzero (by simpa using hc.symm)
    rw [← Projectivization.mk_rep q, ← Projectivization.mk_rep p]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ q.rep_nonzero p.rep_nonzero).mpr ⟨c, hc⟩
  · rintro rfl
    exact ⟨1, one_smul _ _⟩
theorem pointVariety_points {n : ℕ} (p : ProjectivePoint n) :
    (pointVariety p).points = {p} := by
  ext q
  exact pointVariety_mem_iff p q
theorem pointVariety_irreducible {n : ℕ} (p : ProjectivePoint n) :
    (pointVariety p).IsIrreducible :=
  linearProjectivePlane_irreducible _ (span_rep_ne_bot p)
theorem pointVariety_dimension {n : ℕ} (p : ProjectivePoint n) :
    (pointVariety p).dimension = 0 := by
  have h := linearProjectivePlane_dimension _ (span_rep_ne_bot p)
  rw [finrank_span_singleton p.rep_nonzero] at h
  change (pointVariety p).dimension + 1 = 1 at h
  omega
theorem pointVariety_degree {n : ℕ} (p : ProjectivePoint n) : (pointVariety p).degree = 1 :=
  linearProjectivePlane_degree _ (span_rep_ne_bot p)
theorem pointVariety_injective {n : ℕ} : Function.Injective (pointVariety (n := n)) := by
  intro p q h
  have hp : p ∈ (pointVariety p).points := (pointVariety_mem_iff p p).mpr rfl
  rw [h, pointVariety_mem_iff] at hp
  exact hp
theorem pointVariety_affineCone_dimension {n : ℕ} (p : ProjectivePoint n) :
    (pointVariety p).affineCone.dimension = 1 := by
  rw [ProjectiveVariety.dimension_cone _ ⟨p, (pointVariety_mem_iff p p).mpr rfl⟩,
    pointVariety_dimension]
theorem closure_finset_degree {n : ℕ} (T : Finset (ProjectivePoint n)) :
    (ProjectiveVariety.closure (T : Set (ProjectivePoint n))).degree = T.card := by
  classical
  let F : ProjectiveFamily.Family n := T.image pointVariety
  have hpure : ProjectiveFamily.IsPure F 0 := by
    intro V hV
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨pointVariety_irreducible p, pointVariety_dimension p⟩
  have hunion : (⋃ V ∈ F, V.points) = (T : Set (ProjectivePoint n)) := by
    ext q
    simp only [Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨V, hV, hqV⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hV
      rw [pointVariety_mem_iff] at hqV
      exact hqV ▸ hp
    · intro hq
      exact ⟨pointVariety q, Finset.mem_image_of_mem _ hq, (pointVariety_mem_iff q q).mpr rfl⟩
  have hlocus : ProjectiveFamily.locus F = ProjectiveVariety.closure (T : Set _) := by
    change ProjectiveVariety.closure (⋃ V ∈ F, V.points) = _
    rw [hunion]
  rw [← hlocus, ProjectiveFamily.degree_locus F 0 hpure]
  change ∑ V ∈ T.image pointVariety, V.degree = _
  rw [Finset.sum_image (fun p _ q _ h => pointVariety_injective h)]
  simp [pointVariety_degree]
theorem vanishingIdeal_union {n : ℕ} (S S' : Set (ProjectivePoint n)) :
    ProjectiveVariety.vanishingIdeal (S ∪ S') =
      ProjectiveVariety.vanishingIdeal S ⊓ ProjectiveVariety.vanishingIdeal S' := by
  ext f
  simp only [ProjectiveVariety.vanishingIdeal, Submodule.mem_inf,
    MvPolynomial.mem_vanishingIdeal_iff, ProjectiveVariety.nonzeroRepresentatives,
    Set.mem_setOf_eq, Set.mem_union]
  constructor
  · intro h
    exact ⟨fun x ⟨hx, hS⟩ => h x ⟨hx, Or.inl hS⟩, fun x ⟨hx, hS⟩ => h x ⟨hx, Or.inr hS⟩⟩
  · rintro ⟨h1, h2⟩ x ⟨hx, hS | hS⟩
    · exact h1 x ⟨hx, hS⟩
    · exact h2 x ⟨hx, hS⟩
theorem vanishingIdeal_finset {n : ℕ} (T : Finset (ProjectivePoint n)) :
    ProjectiveVariety.vanishingIdeal (T : Set (ProjectivePoint n)) =
      ⨅ p ∈ T, (pointVariety p).ideal := by
  ext f
  simp only [Submodule.mem_iInf]
  constructor
  · intro hf p hp
    rw [← ProjectiveVariety.vanishingIdeal_points (pointVariety p), pointVariety_points]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro x ⟨hx, hxp⟩
    rw [Set.mem_singleton_iff] at hxp
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hf) x ⟨hx, by rw [hxp]; exact hp⟩
  · intro hf
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro x ⟨hx, hxT⟩
    have hp := hf _ hxT
    have hxp : Projectivization.mk ℂ x hx ∈ (pointVariety (Projectivization.mk ℂ x hx)).points :=
      (pointVariety_mem_iff _ _).mpr rfl
    rw [ProjectiveVariety.mem_points_mk_iff] at hxp
    exact (MvPolynomial.mem_zeroLocus_iff.mp hxp) f hp
theorem sum_insert_le_of_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (a : α)
    (g : α → ℕ) : ∑ x ∈ insert a s, g x ≤ g a + ∑ x ∈ s, g x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    omega
  · rw [Finset.sum_insert ha]
theorem closure_union_finset_degree {n : ℕ} (A : Set (ProjectivePoint n))
    (L : Submodule ℂ (Point n)) (hL : Module.finrank ℂ L = 2)
    (hA : ProjectiveVariety.closure A = linearProjectivePlane L)
    (T : Finset (ProjectivePoint n)) :
    (ProjectiveVariety.closure (A ∪ (T : Set (ProjectivePoint n)))).degree = 1 := by
  classical
  have hLne : L ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hL
    omega
  let W := ProjectiveVariety.closure (A ∪ (T : Set (ProjectivePoint n)))
  let Lc := (linearProjectivePlane L).affineCone
  let Pc : ProjectivePoint n → AffineVariety n := fun p => (pointVariety p).affineCone
  let F : AffineFamily.Family n := insert Lc (T.image Pc)
  have hWideal : W.ideal = Lc.ideal ⊓ ⨅ p ∈ T, (Pc p).ideal := by
    change ProjectiveVariety.vanishingIdeal (A ∪ (T : Set (ProjectivePoint n))) = _
    rw [vanishingIdeal_union, vanishingIdeal_finset]
    congr 1
    change ProjectiveVariety.vanishingIdeal A = (linearProjectivePlane L).ideal
    rw [← hA]
    rfl
  have hFinf : (⨅ V ∈ F, V.ideal) = W.ideal := by
    rw [hWideal]
    ext f
    simp only [Submodule.mem_iInf, Submodule.mem_inf, F, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro h
      exact ⟨h Lc (Or.inl rfl), fun p hp => h (Pc p) (Or.inr ⟨p, hp, rfl⟩)⟩
    · rintro ⟨h1, h2⟩ V (rfl | ⟨p, hp, rfl⟩)
      · exact h1
      · exact h2 p hp
  have hrad : (⨅ V ∈ F, V.ideal).IsRadical := by
    apply Ideal.isRadical_iInf
    intro V
    apply Ideal.isRadical_iInf
    intro _
    exact V.isRadical
  have hWc : W.affineCone = AffineFamily.locus F := by
    apply AffineVariety.ext
    change W.ideal = (⨅ V ∈ F, V.ideal).radical
    rw [hrad.radical, hFinf]
  have hlow : ∀ D, Lc.hilbert D ≤ W.affineCone.hilbert D := by
    intro D
    apply AffineVariety.hilbert_mono
    change W.ideal ≤ Lc.ideal
    rw [hWideal]
    exact inf_le_left
  have hup : ∀ D, W.affineCone.hilbert D ≤ Lc.hilbert D + ∑ p ∈ T, (Pc p).hilbert D := by
    intro D
    have h1 := AffineFamily.hilbert_le_sum F D
    rw [AffineFamily.hilbert, ← hWc] at h1
    refine h1.trans ((sum_insert_le_of_nonneg _ _ _).trans ?_)
    apply Nat.add_le_add_left
    exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  let PW := W.affineCone.hilbertPolynomial
  let PL := Lc.hilbertPolynomial
  let PT := ∑ p ∈ T, (Pc p).hilbertPolynomial
  have hPL : PL.natDegree = 2 := by
    show (linearProjectivePlane L).affineCone.dimension = 2
    rw [linearProjectivePlane_affineCone L hLne, closure_submodule_dimension, hL]
  have hPT : PT.natDegree ≤ 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro p _
    exact (pointVariety_affineCone_dimension p).le
  have hevT : ∀ᶠ D : ℕ in Filter.atTop, ∀ p ∈ T,
      ((Pc p).hilbert D : ℚ) = (Pc p).hilbertPolynomial.eval (D : ℚ) :=
    (Filter.eventually_all_finset T).mpr (fun p _ => (Pc p).hilbert_eventually)
  have hΔ0 : ∀ᶠ D : ℕ in Filter.atTop, 0 ≤ (PW - PL).eval (D : ℚ) := by
    filter_upwards [W.affineCone.hilbert_eventually, Lc.hilbert_eventually] with D hW hL'
    rw [Polynomial.eval_sub, ← hW, ← hL', sub_nonneg]
    exact_mod_cast hlow D
  have hΔle : ∀ᶠ D : ℕ in Filter.atTop, (PW - PL).eval (D : ℚ) ≤ PT.eval (D : ℚ) := by
    filter_upwards [W.affineCone.hilbert_eventually, Lc.hilbert_eventually, hevT]
      with D hW hL' hT
    rw [Polynomial.eval_sub, ← hW, ← hL', Polynomial.eval_finsetSum,
      ← Finset.sum_congr rfl hT, sub_le_iff_le_add']
    exact_mod_cast hup D
  have hΔ : (PW - PL).natDegree ≤ 1 :=
    (OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds _ _ hΔ0 hΔle).trans hPT
  have hPW : PW = PL + (PW - PL) := by ring
  have hcoeff : PW.coeff 2 = PL.coeff 2 := by
    rw [hPW, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt hΔ (by norm_num)), add_zero]
  have hdegW : PW.natDegree = 2 := by
    rw [hPW, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hPL]
  have hLdeg : Lc.degree = 1 := by
    show (linearProjectivePlane L).affineCone.degree = 1
    rw [linearProjectivePlane_affineCone L hLne, closure_submodule_degree]
  rw [← ProjectiveVariety.degree_cone]
  change OAI.QuarticPowerFree.affineDegree W.ideal = 1
  change OAI.QuarticPowerFree.affineDegree Lc.ideal = 1 at hLdeg
  unfold OAI.QuarticPowerFree.affineDegree at hLdeg ⊢
  unfold OAI.QuarticPowerFree.affineDimension at hLdeg ⊢
  change ((PW.natDegree).factorial : ℚ) * PW.coeff PW.natDegree = 1
  change ((PL.natDegree).factorial : ℚ) * PL.coeff PL.natDegree = 1 at hLdeg
  rw [hdegW, hcoeff]
  rw [hPL] at hLdeg
  exact hLdeg
section Fibres
variable {e : ℕ} (C : SkewCoordinates e)
theorem covectorOfPoint_smul (c : ℂ) (y : Point e) :
    covectorOfPoint (c • y) = c • covectorOfPoint y :=
  (pointCovectorLinear e).map_smul c y
theorem secondPoint_smul {n m : ℕ} (c : ℂ) (w : Point (n + m)) :
    secondPoint (c • w) = c • secondPoint w := by
  funext i
  rfl
theorem secondPoint_graphVector (z : Point (skewDim e)) (v : Point e) :
    secondPoint (graphVector C z v) = pointOfCovector ((C.decode z).val v) := by
  simp [graphVector, RulingMaps.secondPoint_joinPoints]
theorem flat_smul_iff (z : Point (skewDim e)) (c : ℂ) (hc : c ≠ 0) (w : Point (e + e)) :
    (C.decode z).val (firstPoint (c • w)) = covectorOfPoint (secondPoint (c • w)) ↔
      (C.decode z).val (firstPoint w) = covectorOfPoint (secondPoint w) := by
  rw [RulingMaps.firstPoint_smul, secondPoint_smul, covectorOfPoint_smul, map_smul]
  constructor
  · intro h
    have := congrArg (fun y => c⁻¹ • y) h
    simpa [smul_smul, inv_mul_cancel₀ hc] using this
  · intro h
    rw [h]
theorem flat_rep_iff (z : Point (skewDim e)) (w : Point (e + e)) (hw : w ≠ 0) :
    z ∈ evaluationFlat C (Projectivization.mk ℂ w hw) ↔
      (C.decode z).val (firstPoint w) = covectorOfPoint (secondPoint w) := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
  change (C.decode z).val (firstPoint (Projectivization.mk ℂ w hw).rep) =
    covectorOfPoint (secondPoint (Projectivization.mk ℂ w hw).rep) ↔ _
  rw [← hc, Units.smul_def]
  exact flat_smul_iff C z c c.ne_zero w
theorem first_ne_zero_of_flat (z : Point (skewDim e)) (w : Point (e + e)) (hw : w ≠ 0)
    (h : (C.decode z).val (firstPoint w) = covectorOfPoint (secondPoint w)) :
    firstPoint w ≠ 0 := by
  intro h0
  have hsec : secondPoint w = 0 := by
    rw [← point_covector_inverse (secondPoint w), ← h, h0, map_zero]
    rfl
  apply hw
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · exact congrFun h0 l
  · exact congrFun hsec l
theorem mem_flat_graphParameter (z : Point (skewDim e)) (v : Point e) (hv : v ≠ 0) :
    z ∈ evaluationFlat C (graphParameter C z v hv) := by
  rw [graphParameter, flat_rep_iff, RulingMaps.firstPoint_graphVector, secondPoint_graphVector,
    covector_point_inverse]
theorem graphParameter_injective (z : Point (skewDim e)) (a : Fin e) (v w : Point e)
    (hv : v ≠ 0) (hw : w ≠ 0) (hva : v a = 1) (hwa : w a = 1)
    (h : graphParameter C z v hv = graphParameter C z w hw) : v = w := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ (graphVector_ne_zero C z v hv)
    (graphVector_ne_zero C z w hw)).mp h
  have hfirst := congrArg firstPoint hc
  rw [RulingMaps.firstPoint_smul, RulingMaps.firstPoint_graphVector,
    RulingMaps.firstPoint_graphVector] at hfirst
  have hca : c = 1 := by
    have := congrFun hfirst a
    simpa [hva, hwa] using this
  rw [hca, one_smul] at hfirst
  exact hfirst.symm
end Fibres
section Count
variable {e : ℕ} (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
theorem aeval_rename_castAdd (w : Point (skewDim e + e)) (f : Poly (skewDim e)) :
    MvPolynomial.aeval w (MvPolynomial.rename (Fin.castAdd e) f) =
      MvPolynomial.aeval (firstPoint w) f := by
  rw [MvPolynomial.aeval_rename]
  rfl
theorem base_le_comap (hcont : ∀ w ∈ Γ.points, firstPoint w ∈ V) :
    V.ideal ≤ Γ.ideal.comap (MvPolynomial.rename (Fin.castAdd e) :
      Poly (skewDim e) →ₐ[ℂ] Poly (skewDim e + e)) := by
  intro f hf
  rw [Ideal.mem_comap, ← Γ.vanishingIdeal_points]
  apply MvPolynomial.mem_vanishingIdeal_iff.mpr
  intro w hw
  rw [aeval_rename_castAdd]
  exact (MvPolynomial.mem_zeroLocus_iff.mp (hcont w hw)) f hf
def baseMap (hcont : ∀ w ∈ Γ.points, firstPoint w ∈ V) :
    (Poly (skewDim e) ⧸ V.ideal) →ₐ[ℂ] (Poly (skewDim e + e) ⧸ Γ.ideal) :=
  Ideal.quotientMapₐ Γ.ideal (MvPolynomial.rename (Fin.castAdd e)) (base_le_comap V Γ hcont)
theorem baseMap_mk (hcont : ∀ w ∈ Γ.points, firstPoint w ∈ V) (f : Poly (skewDim e)) :
    baseMap V Γ hcont (Ideal.Quotient.mk V.ideal f) =
      Ideal.Quotient.mk Γ.ideal (MvPolynomial.rename (Fin.castAdd e) f) := rfl
theorem baseMap_injective (hV : V.IsIrreducible) (H : Poly (skewDim e)) (hH : H ∉ V.ideal)
    (hcont : ∀ w ∈ Γ.points, firstPoint w ∈ V)
    (hdom : ∀ z ∈ workingPoints V H, (directionFiber Γ z).Nonempty) :
    Function.Injective (baseMap V Γ hcont) := by
  rw [injective_iff_map_eq_zero]
  intro r h12
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [baseMap_mk, Ideal.Quotient.eq_zero_iff_mem] at h12
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hfH : f * H ∈ V.ideal := by
    rw [← V.vanishingIdeal_points]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro z hz
    rw [map_mul]
    by_cases hHz : MvPolynomial.aeval z H = 0
    · rw [hHz, mul_zero]
    · obtain ⟨v, hv⟩ := hdom z ⟨hz, hHz⟩
      have hw : joinPoints z v ∈ Γ.points := hv
      have h0 := (MvPolynomial.mem_zeroLocus_iff.mp hw) _ h12
      rw [aeval_rename_castAdd, RulingMaps.firstPoint_joinPoints] at h0
      rw [h0, zero_mul]
  exact ((hV.mem_or_mem hfH).resolve_right hH)
theorem generic_direction_count (hV : V.IsIrreducible) (hΓ : Γ.IsIrreducible)
    (H : Poly (skewDim e)) (hH : H ∉ V.ideal)
    (hcont : ∀ w ∈ Γ.points, firstPoint w ∈ V)
    (hdom : ∀ z ∈ workingPoints V H, (directionFiber Γ z).Nonempty)
    (hdim : Γ.dimension = V.dimension) :
    ∃ g : Poly (skewDim e), g ∉ V.ideal ∧ ∃ r : ℕ, ∀ z ∈ V.points,
      MvPolynomial.aeval z g ≠ 0 →
        (directionFiber Γ z).Finite ∧ (directionFiber Γ z).ncard = r := by
  classical
  letI : V.ideal.IsPrime := hV
  letI : Γ.ideal.IsPrime := hΓ
  let R := Poly (skewDim e) ⧸ V.ideal
  let B := Poly (skewDim e + e) ⧸ Γ.ideal
  let φ := baseMap V Γ hcont
  letI : Algebra R B := φ.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ R B := IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  have hinj : Function.Injective (algebraMap R B) := baseMap_injective V Γ hV H hH hcont hdom
  haveI : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr hinj
  haveI : FaithfulSMul ℂ R :=
    (faithfulSMul_iff_algebraMap_injective ℂ R).mpr (algebraMap ℂ R).injective
  haveI : FaithfulSMul ℂ B :=
    (faithfulSMul_iff_algebraMap_injective ℂ B).mpr (algebraMap ℂ B).injective
  haveI : CharZero R := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  haveI : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  haveI : Algebra.FiniteType R B := Algebra.FiniteType.of_restrictScalars_finiteType ℂ R B
  have hR : Algebra.trdeg ℂ R = (V.dimension : Cardinal) :=
    (GenericFiber.affineDimension_eq_trdeg V.ideal).symm
  have hB : Algebra.trdeg ℂ B = (V.dimension : Cardinal) := by
    rw [← hdim]
    exact (GenericFiber.affineDimension_eq_trdeg Γ.ideal).symm
  haveI : Algebra.IsAlgebraic R B :=
    TrackA.algebraic_of_equal_finite_trdeg ℂ R B V.dimension hR hB
  obtain ⟨g, hg, r, _, hcount⟩ := TrackA.algebraic_finiteType_field_hom_fibers R B
  obtain ⟨g0, rfl⟩ := Ideal.Quotient.mk_surjective g
  refine ⟨g0, fun h => hg (Ideal.Quotient.eq_zero_iff_mem.mpr h), r, ?_⟩
  intro z hz hgz
  have hzle : V.ideal ≤ RingHom.ker (MvPolynomial.aeval z : Poly (skewDim e) →ₐ[ℂ] ℂ).toRingHom :=
    fun f hf => (MvPolynomial.mem_zeroLocus_iff.mp hz) f hf
  let evz : R →+* ℂ := Ideal.Quotient.lift V.ideal
    (MvPolynomial.aeval z : Poly (skewDim e) →ₐ[ℂ] ℂ).toRingHom hzle
  letI : Algebra R ℂ := evz.toAlgebra
  have hevz : ∀ f, algebraMap R ℂ (Ideal.Quotient.mk V.ideal f) = MvPolynomial.aeval z f :=
    fun f => rfl
  haveI : IsScalarTower ℂ R ℂ := IsScalarTower.of_algebraMap_eq (R := ℂ) (S := R) (A := ℂ)
    (fun c => by
    have h1 : algebraMap ℂ R c = Ideal.Quotient.mk V.ideal (MvPolynomial.C c) := rfl
    rw [h1, hevz, MvPolynomial.aeval_C]
    )
  obtain ⟨hfinite, hcard⟩ := hcount ℂ (by rw [hevz]; exact hgz)
  let pt : (B →ₐ[R] ℂ) → Point (skewDim e + e) := fun ψ k =>
    ψ (Ideal.Quotient.mk Γ.ideal (MvPolynomial.X k))
  have hpt_eval : ∀ ψ : B →ₐ[R] ℂ, ∀ f : Poly (skewDim e + e),
      ψ (Ideal.Quotient.mk Γ.ideal f) = MvPolynomial.aeval (pt ψ) f := by
    intro ψ f
    have he : (MvPolynomial.aeval (pt ψ) : Poly (skewDim e + e) →ₐ[ℂ] ℂ) =
        ((ψ.restrictScalars ℂ).comp (Ideal.Quotient.mkₐ ℂ Γ.ideal)) := by
      apply MvPolynomial.algHom_ext
      intro k
      simp [pt]
      rfl
    rw [he]
    rfl
  have hpt_first : ∀ ψ : B →ₐ[R] ℂ, firstPoint (pt ψ) = z := by
    intro ψ
    funext i
    have h1 := ψ.commutes (Ideal.Quotient.mk V.ideal (MvPolynomial.X i))
    change ψ (φ (Ideal.Quotient.mk V.ideal (MvPolynomial.X i))) = _ at h1
    rw [baseMap_mk, hevz, MvPolynomial.rename_X, MvPolynomial.aeval_X] at h1
    exact h1
  have hpt_mem : ∀ ψ : B →ₐ[R] ℂ, pt ψ ∈ Γ.points := by
    intro ψ
    apply MvPolynomial.mem_zeroLocus_iff.mpr
    intro f hf
    rw [← hpt_eval, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  let Ψ : (B →ₐ[R] ℂ) → directionFiber Γ z := fun ψ =>
    ⟨secondPoint (pt ψ), by
      change joinPoints z (secondPoint (pt ψ)) ∈ Γ.points
      rw [← hpt_first ψ, joinPoints_eta]
      exact hpt_mem ψ⟩
  have hΨinj : Function.Injective Ψ := by
    intro ψ1 ψ2 h
    have hsec : secondPoint (pt ψ1) = secondPoint (pt ψ2) := congrArg Subtype.val h
    have hpt : pt ψ1 = pt ψ2 := by
      rw [← joinPoints_eta (pt ψ1), ← joinPoints_eta (pt ψ2), hpt_first, hpt_first, hsec]
    apply AlgHom.ext
    intro b
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hpt_eval, hpt_eval, hpt]
  have hΨsurj : Function.Surjective Ψ := by
    rintro ⟨v, hv⟩
    let w : Point (skewDim e + e) := joinPoints z v
    have hw : w ∈ Γ.points := hv
    let ψ0 : B →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ Γ.ideal (MvPolynomial.aeval w)
      (fun f hf => (MvPolynomial.mem_zeroLocus_iff.mp hw) f hf)
    let ψ : B →ₐ[R] ℂ :=
      { ψ0.toRingHom with
        commutes' := by
          intro r
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
          change ψ0 (φ (Ideal.Quotient.mk V.ideal f)) = _
          rw [baseMap_mk, hevz]
          change MvPolynomial.aeval w (MvPolynomial.rename (Fin.castAdd e) f) = _
          rw [aeval_rename_castAdd, RulingMaps.firstPoint_joinPoints] }
    refine ⟨ψ, ?_⟩
    apply Subtype.ext
    change secondPoint (pt ψ) = v
    have hptw : pt ψ = w := by
      funext k
      change MvPolynomial.aeval w (MvPolynomial.X k) = w k
      exact MvPolynomial.aeval_X w k
    rw [hptw, RulingMaps.secondPoint_joinPoints]
  have hbij : Function.Bijective Ψ := ⟨hΨinj, hΨsurj⟩
  haveI := hfinite
  haveI : Finite (directionFiber Γ z) := Finite.of_surjective Ψ hΨsurj
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_of_bijective Ψ hbij, hcard]
end Count
end
end DistinctDistances.TrackB.B11
end

-- DistinctDistances.TrackB.BoundaryParameterAux
noncomputable section
namespace DistinctDistances.TrackB.B11
noncomputable section
open scoped BigOperators
open LinearMap (BilinForm)
local instance ddLocal873x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
section Chart
variable {e : ℕ} (C : SkewCoordinates e) (i : Fin e)
theorem wedge_apply (y v w : Point e) :
    ((C.decode (coordinateWedge C i y)).val v) w =
      v i * covectorOfPoint y w - covectorOfPoint y v * w i := by
  have h : C.decode (coordinateWedge C i y) = coordinateWedgeForm i
      (covectorOfPoint y) := by
    simp [coordinateWedge, pointCovectorLinear]
  have hval := congrArg Subtype.val h
  have happly := congrArg (fun B : BilinForm ℂ (Point e) => B v w) hval
  simpa [coordinateWedgeForm, BilinForm.linMulLin_apply,
    LinearMap.proj_apply] using happly
def chartKernel : Submodule ℂ (Point (skewDim e)) :=
  LinearMap.ker ((alternatingEvaluation (Pi.single i (1 : ℂ) : Point e)).comp
    C.decode.toLinearMap)
theorem chartKernel_finrank : Module.finrank ℂ (chartKernel C i) = flatDim e := by
  have hv : (Pi.single i (1 : ℂ) : Point e) ≠ 0 := by
    intro h
    have := congrFun h i
    simp at this
  have hEq := (C.decode.ofSubmodule' (LinearMap.ker
    (alternatingEvaluation (Pi.single i (1 : ℂ) : Point e)))).finrank_eq
  change Module.finrank ℂ (chartKernel C i) =
    Module.finrank ℂ (LinearMap.ker (alternatingEvaluation (Pi.single i (1 : ℂ) : Point e)))
    at hEq
  rw [hEq, alternatingEvaluation_kernel_finrank _ hv, Module.finrank_fin_fun]
  rfl
def zOf (x : Point (e + e)) (z' : Point (skewDim e)) : Point (skewDim e) :=
  z' + coordinateWedge C i (secondPoint x) -
    coordinateWedge C i (pointOfCovector ((C.decode z').val (firstPoint x)))
theorem chart_repr (x : Point (e + e)) (hxi : firstPoint x i = 1) (z : Point (skewDim e))
    (hz : (C.decode z).val (firstPoint x) = covectorOfPoint (secondPoint x)) :
    ∃ z' ∈ chartKernel C i, z = zOf C i x z' := by
  let ε : Point e := Pi.single i 1
  let z' := z - coordinateWedge C i (pointOfCovector ((C.decode z).val ε))
  have hεi : ε i = 1 := by simp [ε]
  have hDεε : (C.decode z).val ε ε = 0 := (C.decode z).2.self_eq_zero ε
  refine ⟨z', ?_, ?_⟩
  · change (C.decode z').val ε = 0
    apply LinearMap.ext
    intro w
    simp only [z', map_sub, Submodule.coe_sub, LinearMap.sub_apply, wedge_apply,
      covector_point_inverse, hεi, hDεε, LinearMap.zero_apply]
    ring
  · apply C.decode.injective
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    have hz' : ∀ q, covectorOfPoint (secondPoint x) q = (C.decode z).val (firstPoint x) q :=
      fun q => by rw [hz]
    simp only [zOf, z', map_sub, map_add, Submodule.coe_sub, Submodule.coe_add,
      LinearMap.sub_apply, LinearMap.add_apply, wedge_apply, covector_point_inverse, hz', hxi,
      hεi, hDεε]
    ring
theorem chartKernel_parametrization :
    ∃ ψ : Point (flatDim e) →ₗ[ℂ] Point (skewDim e), Function.Injective ψ ∧
      ∀ z' ∈ chartKernel C i, ∃ t, z' = ψ t := by
  let b : Module.Basis (Fin (flatDim e)) ℂ (chartKernel C i) :=
    (Module.finBasis ℂ (chartKernel C i)).reindex (finCongr (chartKernel_finrank C i))
  let ψ : Point (flatDim e) →ₗ[ℂ] Point (skewDim e) :=
    (chartKernel C i).subtype.comp b.equivFun.symm.toLinearMap
  refine ⟨ψ, Subtype.val_injective.comp b.equivFun.symm.injective, ?_⟩
  intro z' hz'
  refine ⟨b.equivFun ⟨z', hz'⟩, ?_⟩
  simp [ψ]
def xPart (n f : ℕ) : Point (n + f) →ₗ[ℂ] Point n :=
  LinearMap.pi (fun k => LinearMap.proj (Fin.castAdd f k))
def tPart (n f : ℕ) : Point (n + f) →ₗ[ℂ] Point f :=
  LinearMap.pi (fun k => LinearMap.proj (Fin.natAdd n k))
theorem xPart_append {n f : ℕ} (x : Point n) (t : Point f) :
    xPart n f (Fin.append x t) = x := by
  funext k
  simp [xPart]
theorem tPart_append {n f : ℕ} (x : Point n) (t : Point f) :
    tPart n f (Fin.append x t) = t := by
  funext k
  simp [tPart]
variable (ψ : Point (flatDim e) →ₗ[ℂ] Point (skewDim e))
def wedgeEval (z' : Point (skewDim e)) : Point e →ₗ[ℂ] Point (skewDim e) :=
  (coordinateWedge C i).comp ((covectorPointLinear e).comp (C.decode z').val)
def chartPoly (m : Fin (skewDim e)) : Poly ((e + e) + flatDim e) :=
  dualPoly ((LinearMap.proj m).comp (ψ.comp (tPart (e + e) (flatDim e)))) +
    dualPoly ((LinearMap.proj m).comp ((coordinateWedge C i).comp
      ((secondBlockLinear e).comp (xPart (e + e) (flatDim e))))) -
    ∑ l : Fin e, MvPolynomial.X (Fin.castAdd (flatDim e) (Fin.castAdd e l)) *
      dualPoly ((LinearMap.proj m).comp ((coordinateWedge C i).comp
        ((covectorPointLinear e).comp
          ((alternatingEvaluation (Pi.single l (1 : ℂ) : Point e)).comp
            (C.decode.toLinearMap.comp (ψ.comp (tPart (e + e) (flatDim e))))))))
theorem eval_chartPoly (x : Point (e + e)) (t : Point (flatDim e)) (m : Fin (skewDim e)) :
    MvPolynomial.aeval (Fin.append x t) (chartPoly C i ψ m) = zOf C i x (ψ t) m := by
  have hu : firstPoint x = ∑ l : Fin e, firstPoint x l • (Pi.single l (1 : ℂ) : Point e) := by
    simpa using ((Pi.basisFun ℂ (Fin e)).sum_repr (firstPoint x)).symm
  have hlin : coordinateWedge C i (pointOfCovector ((C.decode (ψ t)).val (firstPoint x))) =
      ∑ l : Fin e, firstPoint x l • wedgeEval C i (ψ t) (Pi.single l 1) := by
    change wedgeEval C i (ψ t) (firstPoint x) = _
    conv_lhs => rw [hu]
    rw [map_sum]
    simp only [map_smul]
  simp only [chartPoly, map_sub, map_add, map_sum, map_mul, aeval_dualPoly, MvPolynomial.aeval_X,
    LinearMap.comp_apply, xPart_append, tPart_append, LinearMap.proj_apply,
    secondBlockLinear_apply]
  rw [zOf, Pi.sub_apply, Pi.add_apply, hlin, Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  simp only [Pi.smul_apply, smul_eq_mul, wedgeEval, LinearMap.comp_apply]
  rw [Fin.append_left]
  rfl
end Chart
theorem prime_dim_lt {n : ℕ} {I J : Ideal (Poly n)} [I.IsPrime] [J.IsPrime] (h : I < J) :
    OAI.QuarticPowerFree.affineDimension J < OAI.QuarticPowerFree.affineDimension I := by
  rcases lt_or_eq_of_le (GenericFiber.affineDimension_mono h.le) with hlt | heq
  · exact hlt
  · exact absurd (Request.affine_prime_same_dimension_eq I J h.le rfl heq) h.ne
theorem chart_prime_dim {n : ℕ} (P : Ideal (Poly n)) [P.IsPrime]
    (hP : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
    (G : Poly n) (D : ℕ) (hG : G.IsHomogeneous D) (hGP : G ∉ P) (c : Fin n)
    (N : Ideal (Poly n)) [hN : N.IsPrime]
    (hle : P ⊔ Ideal.span {G} ⊔ Ideal.span {MvPolynomial.X c - 1} ≤ N) :
    OAI.QuarticPowerFree.affineDimension N + 2 ≤ OAI.QuarticPowerFree.affineDimension P := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin n) ℂ
  let N0 : Ideal (Poly n) := (N.homogeneousCore 𝒜).toIdeal
  haveI : N0.IsPrime := hN.homogeneousCore
  have hPN : P ≤ N := le_trans le_sup_left (le_trans le_sup_left hle)
  have hGN : G ∈ N := hle (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self G)))
  have hXN : MvPolynomial.X c - 1 ∈ N :=
    hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hPN0 : P ≤ N0 := by
    have h := Ideal.homogeneousCore_mono 𝒜 hPN
    rw [← hP.toIdeal_homogeneousCore_eq_self]
    exact h
  have hGN0 : G ∈ N0 :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨D, (MvPolynomial.mem_homogeneousSubmodule D G).mpr hG⟩ hGN
  have hXN0 : MvPolynomial.X c - 1 ∉ N0 := by
    intro h
    have h0 := MvPolynomial.homogeneousComponent_mem_of_mem
      (N.homogeneousCore 𝒜).isHomogeneous h 0
    rw [MvPolynomial.homogeneousComponent_zero] at h0
    have hcoeff : (MvPolynomial.X c - 1 : Poly n).coeff 0 = -1 := by
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero_X, MvPolynomial.coeff_zero_one]
      ring
    rw [hcoeff] at h0
    apply (inferInstance : N0.IsPrime).ne_top
    rw [Ideal.eq_top_iff_one]
    have := N0.mul_mem_left (MvPolynomial.C (-1 : ℂ)) h0
    simpa [← map_mul] using this
  have h1 : P < N0 := lt_of_le_of_ne hPN0 (fun h => hGP (h ▸ hGN0))
  have h2 : N0 < N := lt_of_le_of_ne (Ideal.toIdeal_homogeneousCore_le 𝒜 N)
    (fun h => hXN0 (h ▸ hXN))
  have d1 := prime_dim_lt h1
  have d2 := prime_dim_lt h2
  omega
section Boundary
variable {e : ℕ} (C : SkewCoordinates e)
def boundaryChartIdeal (Λ : ProjectiveVariety (e + e)) (G : Poly (e + e)) (i : Fin e) :
    Ideal (Poly (e + e)) :=
  Λ.ideal ⊔ Ideal.span {G} ⊔ Ideal.span {MvPolynomial.X (Fin.castAdd e i) - 1}
theorem boundary_normalized (Λ : ProjectiveVariety (e + e)) (G : Poly (e + e)) (D : ℕ)
    (hG : G.IsHomogeneous D) (p : ProjectivePoint (e + e)) (hp : p ∈ Λ.points)
    (hpG : MvPolynomial.aeval p.rep G = 0) (z : Point (skewDim e))
    (hz : z ∈ evaluationFlat C p) :
    ∃ i : Fin e, ∃ x : Point (e + e), ∃ hx : x ≠ 0, Projectivization.mk ℂ x hx = p ∧
      x ∈ MvPolynomial.zeroLocus ℂ (boundaryChartIdeal Λ G i) ∧ firstPoint x i = 1 ∧
      (C.decode z).val (firstPoint x) = covectorOfPoint (secondPoint x) := by
  have hz' : (C.decode z).val (firstPoint p.rep) = covectorOfPoint (secondPoint p.rep) := hz
  have hfirst := first_ne_zero_of_flat C z p.rep p.rep_nonzero hz'
  obtain ⟨i, hi⟩ : ∃ i, firstPoint p.rep i ≠ 0 := by
    by_contra h
    push Not at h
    exact hfirst (funext h)
  let c : ℂ := (firstPoint p.rep i)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hi
  let x : Point (e + e) := c • p.rep
  have hx : x ≠ 0 := smul_ne_zero hc p.rep_nonzero
  have hmk : Projectivization.mk ℂ x hx = p := by
    conv_rhs => rw [← Projectivization.mk_rep p]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ hx p.rep_nonzero).mpr ⟨c, rfl⟩
  have hxi : firstPoint x i = 1 := by
    simp [x, RulingMaps.firstPoint_smul, c, inv_mul_cancel₀ hi]
  refine ⟨i, x, hx, hmk, ?_, hxi, (flat_smul_iff C z c hc p.rep).mpr hz'⟩
  have hcone : x ∈ Λ.affineCone.points := by
    rw [← ProjectiveVariety.mem_points_mk_iff Λ x hx, hmk]
    exact hp
  apply MvPolynomial.mem_zeroLocus_iff.mpr
  intro f hf
  have hker : boundaryChartIdeal Λ G i ≤
      RingHom.ker (MvPolynomial.aeval x : Poly (e + e) →ₐ[ℂ] ℂ).toRingHom := by
    apply sup_le (sup_le ?_ ?_) ?_
    · intro q hq
      exact (MvPolynomial.mem_zeroLocus_iff.mp hcone) q hq
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change MvPolynomial.aeval x G = 0
      rw [RulingMaps.aeval_smul_of_isHomogeneous hG, hpG, mul_zero]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change MvPolynomial.aeval x (MvPolynomial.X (Fin.castAdd e i) - 1) = 0
      simp only [map_sub, MvPolynomial.aeval_X, map_one]
      rw [show x (Fin.castAdd e i) = firstPoint x i from rfl, hxi, sub_self]
  exact hker hf
theorem boundaryChartIdeal_dim (Λ : ProjectiveVariety (e + e)) (hΛ : Λ.IsIrreducible)
    (k : ℕ) (hΛdim : Λ.dimension = k) (G : Poly (e + e)) (D : ℕ) (hG : G.IsHomogeneous D)
    (hGΛ : G ∉ Λ.ideal) (i : Fin e) (N : Ideal (Poly (e + e))) (hN : N.IsPrime)
    (hle : boundaryChartIdeal Λ G i ≤ N) :
    OAI.QuarticPowerFree.affineDimension N + 1 ≤ k := by
  haveI : Λ.ideal.IsPrime := hΛ
  have hcone := ProjectiveVariety.dimension_cone Λ (ProjectiveFamily.irreducible_points_nonempty Λ hΛ)
  have h := chart_prime_dim Λ.ideal Λ.isHomogeneous G D hG hGΛ (Fin.castAdd e i) N hle
  change OAI.QuarticPowerFree.affineDimension Λ.ideal = Λ.dimension + 1 at hcone
  omega
theorem boundary_flats_avoid (Λ : ProjectiveVariety (e + e)) (hΛ : Λ.IsIrreducible)
    (k : ℕ) (hk : 1 ≤ k) (hΛdim : Λ.dimension = k) (G : Poly (e + e)) (D : ℕ)
    (hG : G.IsHomogeneous D) (hGΛ : G ∉ Λ.ideal)
    (V : AffineVariety (skewDim e)) (hV : V.IsIrreducible)
    (hVdim : V.dimension = flatDim e + k) :
    ∃ g : Poly (skewDim e), g ∉ V.ideal ∧ ∀ z : Point (skewDim e),
      MvPolynomial.aeval z g ≠ 0 → ∀ p ∈ Λ.points, MvPolynomial.aeval p.rep G = 0 →
        z ∉ evaluationFlat C p := by
  classical
  haveI : V.ideal.IsPrime := hV
  have hchart : ∀ i : Fin e, ∃ g : Poly (skewDim e), g ∉ V.ideal ∧
      ∀ z, MvPolynomial.aeval z g ≠ 0 → ∀ x ∈ MvPolynomial.zeroLocus ℂ (boundaryChartIdeal Λ G i),
        firstPoint x i = 1 → (C.decode z).val (firstPoint x) ≠ covectorOfPoint (secondPoint x) := by
    intro i
    obtain ⟨ψ, _, hψ⟩ := chartKernel_parametrization C i
    have hB : (((k - 1) + flatDim e : ℕ) : Cardinal) <
        Algebra.trdeg ℂ (Poly (skewDim e) ⧸ V.ideal) := by
      rw [← GenericFiber.affineDimension_eq_trdeg]
      change (((k - 1) + flatDim e : ℕ) : Cardinal) < (V.dimension : Cardinal)
      rw [hVdim]
      exact_mod_cast (by omega : (k - 1) + flatDim e < flatDim e + k)
    obtain ⟨g, hg, hvan⟩ := DegreeFacts.exists_vanishing_on_parametrized_image
      (boundaryChartIdeal Λ G i)
      (fun N hN hle => by
        have := boundaryChartIdeal_dim Λ hΛ k hΛdim G D hG hGΛ i N hN hle
        omega)
      (chartPoly C i ψ) (Ideal.Quotient.mkₐ ℂ V.ideal) (Ideal.Quotient.mkₐ_surjective ℂ _) hB
    refine ⟨g, fun h => hg (by
      rw [Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h), ?_⟩
    intro z hgz x hx hxi hflat
    obtain ⟨z', hz', hzz⟩ := chart_repr C i x hxi z hflat
    obtain ⟨t, rfl⟩ := hψ z' hz'
    apply hgz
    have h0 := hvan x hx t
    have hpt : (fun m => MvPolynomial.aeval (Fin.append x t) (chartPoly C i ψ m)) = z := by
      funext m
      rw [eval_chartPoly, hzz]
    rwa [hpt] at h0
  choose gs hgs hgv using hchart
  refine ⟨∏ i, gs i, ?_, ?_⟩
  · intro hmem
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact hgs i hi
  · intro z hgz p hp hpG hz
    obtain ⟨i, x, hx0, _, hx, hxi, hflat⟩ := boundary_normalized C Λ G D hG p hp hpG z hz
    apply hgv i z ?_ x hx hxi hflat
    intro h0
    apply hgz
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
def polyQuotientMap (n : ℕ) (I : Ideal (Poly n)) :
    Poly (n + 1) →ₐ[ℂ] Polynomial (Poly n ⧸ I) :=
  MvPolynomial.aeval (Fin.snoc (fun m => Polynomial.C (Ideal.Quotient.mk I (MvPolynomial.X m)))
    Polynomial.X)
theorem polyQuotientMap_rename (n : ℕ) (I : Ideal (Poly n)) (f : Poly n) :
    polyQuotientMap n I (MvPolynomial.rename Fin.castSucc f) =
      Polynomial.C (Ideal.Quotient.mk I f) := by
  have h : (polyQuotientMap n I).comp (MvPolynomial.rename Fin.castSucc) =
      (Polynomial.CAlgHom).comp (Ideal.Quotient.mkₐ ℂ I) := by
    apply MvPolynomial.algHom_ext
    intro m
    simp [polyQuotientMap]
  exact congrArg (fun φ : Poly n →ₐ[ℂ] Polynomial (Poly n ⧸ I) => φ f) h
theorem polyQuotientMap_surjective (n : ℕ) (I : Ideal (Poly n)) :
    Function.Surjective (polyQuotientMap n I) := by
  intro q
  induction q using Polynomial.induction_on with
  | C a =>
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨_, polyQuotientMap_rename n I f⟩
  | add p q hp hq =>
      obtain ⟨f, rfl⟩ := hp
      obtain ⟨g, rfl⟩ := hq
      exact ⟨f + g, map_add _ _ _⟩
  | monomial k a h =>
      obtain ⟨f, hf⟩ := h
      refine ⟨f * MvPolynomial.X (Fin.last n), ?_⟩
      rw [map_mul, hf, pow_succ, ← mul_assoc]
      congr 1
      simp [polyQuotientMap]
theorem eval_polyQuotientMap (n : ℕ) (I : Ideal (Poly n)) (z : Point n)
    (hz : I ≤ RingHom.ker (MvPolynomial.aeval z : Poly n →ₐ[ℂ] ℂ).toRingHom)
    (F : Poly (n + 1)) (T : ℂ) :
    ((polyQuotientMap n I F).map (Ideal.Quotient.lift I
      (MvPolynomial.aeval z : Poly n →ₐ[ℂ] ℂ).toRingHom hz)).eval T =
      MvPolynomial.aeval (Fin.snoc z T : Point (n + 1)) F := by
  let ev := Ideal.Quotient.lift I (MvPolynomial.aeval z : Poly n →ₐ[ℂ] ℂ).toRingHom hz
  have h : ((Polynomial.evalRingHom T).comp (Polynomial.mapRingHom ev)).comp
      (polyQuotientMap n I).toRingHom =
      (MvPolynomial.aeval (Fin.snoc z T : Point (n + 1)) : Poly (n + 1) →ₐ[ℂ] ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [polyQuotientMap, ev]
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.lift_mk]
      simp
    · intro m
      refine Fin.lastCases ?_ (fun m => ?_) m
      · simp [polyQuotientMap]
      · simp [polyQuotientMap, ev]
  exact RingHom.congr_fun h F
theorem boundary_flats_finite (Λ : ProjectiveVariety (e + e)) (hΛ : Λ.IsIrreducible)
    (k : ℕ) (hΛdim : Λ.dimension = k + 1) (G : Poly (e + e)) (D : ℕ)
    (hG : G.IsHomogeneous D) (hGΛ : G ∉ Λ.ideal)
    (V : AffineVariety (skewDim e)) (hV : V.IsIrreducible)
    (hVdim : V.dimension = flatDim e + k) :
    ∃ g : Poly (skewDim e), g ∉ V.ideal ∧ ∀ z ∈ V.points,
      MvPolynomial.aeval z g ≠ 0 →
        {p | p ∈ Λ.points ∧ MvPolynomial.aeval p.rep G = 0 ∧ z ∈ evaluationFlat C p}.Finite := by
  classical
  haveI : V.ideal.IsPrime := hV
  have hchart : ∀ i : Fin e, ∀ c : Fin (e + e), ∃ g : Poly (skewDim e), g ∉ V.ideal ∧
      ∀ z ∈ V.points, MvPolynomial.aeval z g ≠ 0 →
        {T : ℂ | ∃ x ∈ MvPolynomial.zeroLocus ℂ (boundaryChartIdeal Λ G i),
          firstPoint x i = 1 ∧ (C.decode z).val (firstPoint x) = covectorOfPoint (secondPoint x) ∧
            x c = T}.Finite := by
    intro i c
    obtain ⟨ψ, _, hψ⟩ := chartKernel_parametrization C i
    have hB : ((k + flatDim e : ℕ) : Cardinal) <
        Algebra.trdeg ℂ (Polynomial (Poly (skewDim e) ⧸ V.ideal)) := by
      rw [GenericFiber.trdeg_polynomial_quotient]
      change ((k + flatDim e : ℕ) : Cardinal) < (V.dimension : Cardinal) + 1
      rw [hVdim]
      exact_mod_cast (by omega : k + flatDim e < flatDim e + k + 1)
    let Φ : Fin (skewDim e + 1) → Poly ((e + e) + flatDim e) :=
      Fin.snoc (chartPoly C i ψ) (MvPolynomial.X (Fin.castAdd (flatDim e) c))
    obtain ⟨F, hF, hvan⟩ := DegreeFacts.exists_vanishing_on_parametrized_image
      (boundaryChartIdeal Λ G i)
      (fun N hN hle => by
        have := boundaryChartIdeal_dim Λ hΛ (k + 1) hΛdim G D hG hGΛ i N hN hle
        omega)
      Φ (polyQuotientMap (skewDim e) V.ideal) (polyQuotientMap_surjective _ _) hB
    obtain ⟨n, hn⟩ : ∃ n, (polyQuotientMap (skewDim e) V.ideal F).coeff n ≠ 0 := by
      by_contra h
      push Not at h
      exact hF (Polynomial.ext (by simpa using h))
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective
      ((polyQuotientMap (skewDim e) V.ideal F).coeff n)
    refine ⟨g, fun h => hn (by rw [← hg]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h), ?_⟩
    intro z hz hgz
    have hzle : V.ideal ≤ RingHom.ker (MvPolynomial.aeval z : Poly (skewDim e) →ₐ[ℂ] ℂ).toRingHom :=
      fun f hf => (MvPolynomial.mem_zeroLocus_iff.mp hz) f hf
    let q := (polyQuotientMap (skewDim e) V.ideal F).map (Ideal.Quotient.lift V.ideal
      (MvPolynomial.aeval z : Poly (skewDim e) →ₐ[ℂ] ℂ).toRingHom hzle)
    have hq : q ≠ 0 := by
      intro h0
      have := congrArg (fun r : Polynomial ℂ => r.coeff n) h0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero, ← hg] at this
      exact hgz this
    apply (Polynomial.finite_setOfPred_isRoot hq).subset
    rintro T ⟨x, hx, hxi, hflat, rfl⟩
    obtain ⟨z', hz', hzz⟩ := chart_repr C i x hxi z hflat
    obtain ⟨t, rfl⟩ := hψ z' hz'
    change q.eval (x c) = 0
    rw [eval_polyQuotientMap]
    have h0 := hvan x hx t
    have hpt : (fun m => MvPolynomial.aeval (Fin.append x t) (Φ m)) =
        (Fin.snoc z (x c) : Point (skewDim e + 1)) := by
      funext m
      refine Fin.lastCases ?_ (fun m => ?_) m
      · simp only [Φ, Fin.snoc_last, MvPolynomial.aeval_X, Fin.append_left]
      · simp only [Φ, Fin.snoc_castSucc]
        rw [eval_chartPoly, hzz]
    rwa [hpt] at h0
  choose gs hgs hfin using hchart
  refine ⟨∏ i, ∏ c, gs i c, ?_, ?_⟩
  · intro hmem
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    obtain ⟨c, _, hc⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    exact hgs i c hc
  · intro z hz hgz
    have hgic : ∀ i c, MvPolynomial.aeval z (gs i c) ≠ 0 := by
      intro i c h0
      apply hgz
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ c) h0
    let X : Fin e → Set (Point (e + e)) := fun i => Set.pi Set.univ (fun c =>
      {T : ℂ | ∃ x ∈ MvPolynomial.zeroLocus ℂ (boundaryChartIdeal Λ G i),
          firstPoint x i = 1 ∧ (C.decode z).val (firstPoint x) = covectorOfPoint (secondPoint x) ∧
            x c = T})
    have hX : ∀ i, (X i).Finite := fun i =>
      Set.Finite.pi (fun c => hfin i c z hz (hgic i c))
    let Y : Fin e → Set (ProjectivePoint (e + e)) := fun i =>
      Projectivization.mk' ℂ '' {v : {v : Point (e + e) // v ≠ 0} | v.1 ∈ X i}
    have hY : ∀ i, (Y i).Finite := fun i =>
      ((hX i).preimage Subtype.val_injective.injOn).image _
    apply (Set.finite_iUnion hY).subset
    rintro p ⟨hp, hpG, hzp⟩
    obtain ⟨i, x, hx0, hmk, hx, hxi, hflat⟩ := boundary_normalized C Λ G D hG p hp hpG z hzp
    refine Set.mem_iUnion.mpr ⟨i, ⟨⟨x, hx0⟩, ?_, hmk⟩⟩
    intro c _
    exact ⟨x, hx, hxi, hflat, rfl⟩
end Boundary
theorem closure_punctured_plane {n : ℕ} (ψ : Point 2 →ₗ[ℂ] Point n) (hψ : Function.Injective ψ) :
    ProjectiveVariety.closure {p | ∃ t : Point 2, t 0 ≠ 0 ∧ ∃ ht : ψ t ≠ 0,
      Projectivization.mk ℂ (ψ t) ht = p} = linearProjectivePlane (LinearMap.range ψ) := by
  apply ProjectiveVariety.ext
  change ProjectiveVariety.vanishingIdeal _ = ProjectiveVariety.vanishingIdeal _
  apply le_antisymm
  · intro f hf
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro x ⟨hx0, y, ⟨s, rfl⟩, hy0, hxy⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ hy0 hx0).mp hxy
    let q : Poly 2 := affineLinearPullback 0 ψ f
    have hq : ∀ t : Point 2, MvPolynomial.aeval t q = MvPolynomial.aeval (ψ t) f := by
      intro t
      rw [eval_affineLinearPullback, zero_add]
    have hXq : MvPolynomial.X 0 * q = 0 := by
      apply MvPolynomial.funext
      intro t
      rw [map_mul, map_zero, MvPolynomial.eval_X]
      by_cases ht : t 0 = 0
      · rw [ht, zero_mul]
      · have htne : ψ t ≠ 0 := by
          intro h0
          apply ht
          have := hψ (h0.trans (map_zero ψ).symm)
          rw [this]
          rfl
        have hmem := (MvPolynomial.mem_vanishingIdeal_iff.mp hf) (ψ t) ⟨htne, t, ht, htne, rfl⟩
        have hqt : MvPolynomial.eval t q = MvPolynomial.aeval (ψ t) f := by
          rw [← hq t, MvPolynomial.aeval_eq_eval]
        rw [hqt, hmem, mul_zero]
    have hq0 : q = 0 := (mul_eq_zero.mp hXq).resolve_left (MvPolynomial.X_ne_zero 0)
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hy0
      rw [← hc, zero_smul]
    have hx : x = ψ (c⁻¹ • s) := by
      rw [map_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hx, ← hq, hq0, map_zero]
  · apply MvPolynomial.vanishingIdeal_anti_mono
    rintro x ⟨hx0, t, _, ht, hxt⟩
    exact ⟨hx0, ψ t, ⟨t, rfl⟩, ht, hxt⟩
theorem finrank_range_two {n : ℕ} (ψ : Point 2 →ₗ[ℂ] Point n) (hψ : Function.Injective ψ) :
    Module.finrank ℂ (LinearMap.range ψ) = 2 := by
  rw [LinearMap.finrank_range_of_inj hψ, Module.finrank_fin_fun]
section Graph
variable {e : ℕ} (C : SkewCoordinates e)
theorem point_ext {n m : ℕ} (w w' : Point (n + m)) (h1 : firstPoint w = firstPoint w')
    (h2 : secondPoint w = secondPoint w') : w = w' := by
  rw [← joinPoints_eta w, ← joinPoints_eta w', h1, h2]
def graphLinear (z : Point (skewDim e)) : Point e →ₗ[ℂ] Point (e + e) where
  toFun v := graphVector C z v
  map_add' v w := by
    apply point_ext
    · change firstPoint (graphVector C z (v + w)) =
        firstPoint (graphVector C z v) + firstPoint (graphVector C z w)
      simp only [RulingMaps.firstPoint_graphVector]
    · change secondPoint (graphVector C z (v + w)) =
        secondPoint (graphVector C z v) + secondPoint (graphVector C z w)
      simp only [secondPoint_graphVector, map_add]
      exact (covectorPointLinear e).map_add _ _
  map_smul' c v := by
    apply point_ext
    · change firstPoint (graphVector C z (c • v)) = c • firstPoint (graphVector C z v)
      simp only [RulingMaps.firstPoint_graphVector]
    · change secondPoint (graphVector C z (c • v)) = c • secondPoint (graphVector C z v)
      simp only [secondPoint_graphVector, map_smul]
      exact (covectorPointLinear e).map_smul _ _
theorem graphLinear_apply (z : Point (skewDim e)) (v : Point e) :
    graphLinear C z v = graphVector C z v := rfl
theorem graphLinear_injective (z : Point (skewDim e)) : Function.Injective (graphLinear C z) := by
  intro v w h
  have := congrArg firstPoint h
  simpa [graphLinear_apply, RulingMaps.firstPoint_graphVector] using this
end Graph
section Assembly
variable {e : ℕ} (C : SkewCoordinates e) (a : Fin e)
theorem single_ne_zero' : (Pi.single a (1 : ℂ) : Point e) ≠ 0 := by
  intro h
  have := congrFun h a
  simp at this
def gpt (z : Point (skewDim e)) (v : Point e) : ProjectivePoint (e + e) :=
  if hv : v ≠ 0 then graphParameter C z v hv
  else graphParameter C z (Pi.single a 1) (single_ne_zero' a)
theorem gpt_eq (z : Point (skewDim e)) (v : Point e) (hv : v ≠ 0) :
    gpt C a z v = graphParameter C z v hv := by
  simp [gpt, hv]
variable {h j N : ℕ} (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
  (H : Poly (skewDim e))
theorem generic_point_fiber_degree_aux (hh : 1 ≤ h) (hd : V.dimension = flatDim e + h)
    (R : IsRulingIncidence C V Γ H a j N)
    (hΛdim : (parameterClosure C Γ H).dimension = h + j) :
    ∃ d : ℚ, 0 < d ∧ d ≤ (N : ℚ) ∧ (j = 1 → d = 1) ∧
      ∃ g : Poly (skewDim e), g ∉ V.ideal ∧ ∀ z ∈ workingPoints V H,
        MvPolynomial.aeval z g ≠ 0 →
          (ProjectiveVariety.closure
            {p | p ∈ parameterClosure C Γ H ∧ z ∈ evaluationFlat C p}).degree = d := by
  classical
  let Λ := parameterClosure C Γ H
  have hΛ : Λ.IsIrreducible := parameterClosure_irreducible C V Γ H a R
  haveI : V.ideal.IsPrime := R.variety_irreducible
  obtain ⟨G, D, hG, hGΛ, hinside⟩ := Request.polynomial_projective_image_contains_open
    Γ R.incidence_irreducible (rulingOpenPolynomial H) (rulingOpenPolynomial_not_mem C V Γ H a R)
    (rulingGraphPolynomials C) (fun w hw _ => rulingGraphPolynomials_nonzero C V Γ H a R w hw)
  rw [ruling_polynomial_projective_image C V Γ H a R] at hGΛ hinside
  have hnorm : ∀ z v, v ∈ directionFiber Γ z → v a = 1 := by
    intro z v hv
    have := R.normalized _ hv
    rwa [RulingMaps.secondPoint_joinPoints] at this
  have hvne : ∀ z v, v ∈ directionFiber Γ z → v ≠ 0 := by
    intro z v hv h0
    have := hnorm z v hv
    rw [h0] at this
    exact zero_ne_one this
  have hsplit : ∀ z ∈ workingPoints V H,
      {p | p ∈ parameterClosure C Γ H ∧ z ∈ evaluationFlat C p} =
        gpt C a z '' directionFiber Γ z ∪
          {p | p ∈ Λ.points ∧ MvPolynomial.aeval p.rep G = 0 ∧ z ∈ evaluationFlat C p} := by
    intro z hz
    ext p
    constructor
    · rintro ⟨hpΛ, hzp⟩
      by_cases hpG : MvPolynomial.aeval p.rep G = 0
      · exact Or.inr ⟨hpΛ, hpG, hzp⟩
      · left
        have hpim : p ∈ parameterImage C Γ H := hinside p hpΛ hpG
        obtain ⟨v, hv, hv0, rfl⟩ := (R.full_parameter_fibers p hpim z hz).mp hzp
        exact ⟨v, hv.1, gpt_eq C a z v hv0⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨hpΛ, _, hzp⟩)
      · have hv0 := hvne z v hv
        rw [gpt_eq C a z v hv0]
        refine ⟨?_, mem_flat_graphParameter C z v hv0⟩
        apply ProjectiveVariety.subset_closure
        refine ⟨z, v, ⟨hv, ?_⟩, hv0, rfl⟩
        rw [RulingMaps.firstPoint_joinPoints]
        exact hz.2
      · exact ⟨hpΛ, hzp⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp R.fiber_cases with hj | hj
  ·
    subst hj
    have hΛdim0 : Λ.dimension = h := by simpa using hΛdim
    obtain ⟨gB, hgB, hB⟩ := boundary_flats_avoid C Λ hΛ h hh hΛdim0 G D hG hGΛ V
      R.variety_irreducible hd
    have hΓdim : Γ.dimension = V.dimension := by simpa using R.incidence_dimension
    obtain ⟨gC, hgC, r, hcount⟩ := generic_direction_count V Γ R.variety_irreducible
      R.incidence_irreducible H R.nonzero_section R.point_containment R.dominant hΓdim
    have hg : gB * gC ∉ V.ideal := fun hm =>
      ((inferInstance : V.ideal.IsPrime).mem_or_mem hm).elim hgB hgC
    obtain ⟨z0, hz0, hz0g⟩ := GenericFiber.exists_point_of_not_mem V (gB * gC * H)
      (fun hm => ((inferInstance : V.ideal.IsPrime).mem_or_mem hm).elim hg R.nonzero_section)
    simp only [map_mul] at hz0g
    have hz0w : z0 ∈ workingPoints V H := ⟨hz0, right_ne_zero_of_mul hz0g⟩
    have hgC0 : MvPolynomial.aeval z0 gC ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hz0g)
    obtain ⟨hfin0, hcard0⟩ := hcount z0 hz0 hgC0
    have hrpos : 0 < r := hcard0 ▸ (Set.ncard_pos hfin0).mpr (R.dominant z0 hz0w)
    have hrN : r ≤ N := hcard0 ▸ (R.finite_fiber rfl z0 hz0w).2
    refine ⟨r, by exact_mod_cast hrpos, by exact_mod_cast hrN, fun h1 => absurd h1 (by norm_num),
      gB * gC, hg, ?_⟩
    intro z hz hgz
    rw [map_mul] at hgz
    have hgBz : MvPolynomial.aeval z gB ≠ 0 := left_ne_zero_of_mul hgz
    have hgCz : MvPolynomial.aeval z gC ≠ 0 := right_ne_zero_of_mul hgz
    obtain ⟨hfin, hcard⟩ := hcount z hz.1 hgCz
    have hbd : {p | p ∈ Λ.points ∧ MvPolynomial.aeval p.rep G = 0 ∧ z ∈ evaluationFlat C p} =
        ∅ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, hpG, hzp⟩
      exact hB z hgBz p hp hpG hzp
    rw [hsplit z hz, hbd, Set.union_empty]
    have hinj : Set.InjOn (gpt C a z) (directionFiber Γ z) := by
      intro v hv w hw hvw
      rw [gpt_eq C a z v (hvne z v hv), gpt_eq C a z w (hvne z w hw)] at hvw
      exact graphParameter_injective C z a v w _ _ (hnorm z v hv) (hnorm z w hw) hvw
    have hfinI := hfin.image (gpt C a z)
    rw [← hfinI.coe_toFinset, closure_finset_degree, ← Set.ncard_eq_toFinset_card _ hfinI,
      hinj.ncard_image, hcard]
  ·
    subst hj
    obtain ⟨gB, hgB, hB⟩ := boundary_flats_finite C Λ hΛ h hΛdim G D hG hGΛ V
      R.variety_irreducible hd
    refine ⟨1, one_pos, by exact_mod_cast R.bound_positive, fun _ => rfl, gB, hgB, ?_⟩
    intro z hz hgz
    have hBfin := hB z hz.1 hgz
    obtain ⟨b, a', ha', hline⟩ := R.line_fiber rfl z hz
    have hb : b ∈ directionFiber Γ z := by
      rw [hline]
      exact ⟨0, by simp⟩
    have hba : b + a' ∈ directionFiber Γ z := by
      rw [hline]
      exact ⟨1, by simp⟩
    have hb_a : b a = 1 := hnorm z b hb
    have ha'_a : a' a = 0 := by
      have := hnorm z _ hba
      rw [Pi.add_apply, hb_a] at this
      linear_combination this
    let lin : Point 2 →ₗ[ℂ] Point e :=
      (LinearMap.proj 0).smulRight b + (LinearMap.proj 1).smulRight a'
    have hlin : ∀ t : Point 2, lin t = t 0 • b + t 1 • a' := fun t => rfl
    have hlin_inj : Function.Injective lin := by
      rw [injective_iff_map_eq_zero]
      intro t ht
      rw [hlin] at ht
      have h0 : t 0 = 0 := by
        have := congrFun ht a
        simpa [hb_a, ha'_a] using this
      rw [h0, zero_smul, zero_add, smul_eq_zero] at ht
      have h1 : t 1 = 0 := ht.resolve_right ha'
      funext k
      fin_cases k
      · exact h0
      · exact h1
    let ψ := (graphLinear C z).comp lin
    have hψ : Function.Injective ψ := (graphLinear_injective C z).comp hlin_inj
    have himage : gpt C a z '' directionFiber Γ z =
        {p | ∃ t : Point 2, t 0 ≠ 0 ∧ ∃ ht : ψ t ≠ 0, Projectivization.mk ℂ (ψ t) ht = p} := by
      ext p
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv' := hv
        rw [hline] at hv'
        obtain ⟨s, rfl⟩ := hv'
        let t : Point 2 := ![1, s]
        have hψt : ψ t = graphVector C z (b + s • a') := by
          change graphLinear C z (lin t) = _
          rw [hlin, graphLinear_apply]
          simp [t]
        refine ⟨t, by simp [t], hψt ▸ graphVector_ne_zero C z _ (hvne z _ hv), ?_⟩
        rw [gpt_eq C a z _ (hvne z _ hv), graphParameter]
        exact RulingMaps.mk_congr hψt _ _
      · rintro ⟨t, ht0, htne, rfl⟩
        let v : Point e := (t 0)⁻¹ • lin t
        have hv : v ∈ directionFiber Γ z := by
          rw [hline]
          refine ⟨(t 0)⁻¹ * t 1, ?_⟩
          simp only [v, hlin, smul_add, smul_smul, inv_mul_cancel₀ ht0, one_smul]
        refine ⟨v, hv, ?_⟩
        rw [gpt_eq C a z v (hvne z v hv), graphParameter]
        apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ htne).mpr
        refine ⟨(t 0)⁻¹, ?_⟩
        change (t 0)⁻¹ • graphLinear C z (lin t) = graphLinear C z v
        rw [← map_smul]
    rw [hsplit z hz, himage, ← hBfin.coe_toFinset]
    exact closure_union_finset_degree _ (LinearMap.range ψ) (finrank_range_two ψ hψ)
      (closure_punctured_plane ψ hψ) _
end Assembly
end
end DistinctDistances.TrackB.B11
end
