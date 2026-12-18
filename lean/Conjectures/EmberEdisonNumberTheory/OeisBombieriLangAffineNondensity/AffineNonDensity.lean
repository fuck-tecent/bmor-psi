import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Irreducible

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace BombieriLangTransfer

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

noncomputable def algHomPoint (φ : A →ₐ[K] K) : PrimeSpectrum A :=
  PrimeSpectrum.comap φ.toRingHom (IsLocalRing.closedPoint K)

def AlgebraPoints : Set (PrimeSpectrum A) :=
  Set.range (algHomPoint (K := K) (A := A))

lemma algHom_surjective (φ : A →ₐ[K] K) : Function.Surjective φ := by
  intro k
  exact ⟨algebraMap K A k, φ.commutes k⟩

lemma algHomPoint_asIdeal (φ : A →ₐ[K] K) :
    (algHomPoint φ).asIdeal = RingHom.ker φ.toRingHom := by
  change Ideal.comap φ.toRingHom (IsLocalRing.maximalIdeal K) = _
  rw [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]

lemma algHomPoint_injective :
    Function.Injective (algHomPoint (K := K) (A := A)) := by
  intro φ ψ h
  have hker : RingHom.ker φ.toRingHom = RingHom.ker ψ.toRingHom := by
    rw [← algHomPoint_asIdeal φ, ← algHomPoint_asIdeal ψ, h]
  apply AlgHom.ext
  intro a
  have hmem : a - algebraMap K A (φ a) ∈ RingHom.ker φ.toRingHom := by
    apply RingHom.mem_ker.mpr
    change φ (a - algebraMap K A (φ a)) = 0
    rw [map_sub, φ.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [hker] at hmem
  have hz : ψ (a - algebraMap K A (φ a)) = 0 := RingHom.mem_ker.mp hmem
  rw [map_sub, ψ.commutes, Algebra.algebraMap_self_apply] at hz
  exact (sub_eq_zero.mp hz).symm

lemma exists_nonzero_mem_of_finite [IsDomain A] (hAnotfield : ¬ IsField A)
    (s : Finset (A →ₐ[K] K)) :
    ∃ f : A, f ≠ 0 ∧ ∀ φ ∈ s, φ f = 0 := by
  classical
  have hwitness (φ : A →ₐ[K] K) : ∃ f : A, f ≠ 0 ∧ φ f = 0 := by
    have hm := RingHom.ker_isMaximal_of_surjective φ.toRingHom (algHom_surjective φ)
    have hlt : (⊥ : Ideal A) < RingHom.ker φ.toRingHom :=
      bot_lt_iff_ne_bot.mpr (Ring.ne_bot_of_isMaximal_of_not_isField hm hAnotfield)
    obtain ⟨f, hker, hbot⟩ := SetLike.exists_of_lt hlt
    exact ⟨f, fun hz => hbot (by simp [hz]), hker⟩
  choose f hne hzero using hwitness
  refine ⟨∏ φ ∈ s, f φ, Finset.prod_ne_zero_iff.mpr (fun φ _ => hne φ), ?_⟩
  intro φ hφ
  rw [map_prod]
  exact Finset.prod_eq_zero hφ (hzero φ)

lemma finite_algHomPoints_subset_zeroLocus [IsDomain A]
    (hAnotfield : ¬ IsField A) (s : Finset (A →ₐ[K] K)) :
    ∃ f : A, f ≠ 0 ∧
      algHomPoint (K := K) (A := A) '' (s : Set (A →ₐ[K] K)) ⊆
        PrimeSpectrum.zeroLocus {f} := by
  obtain ⟨f, hf0, hzero⟩ := exists_nonzero_mem_of_finite hAnotfield s
  refine ⟨f, hf0, ?_⟩
  rintro p hp
  obtain ⟨φ, hφ, rfl⟩ := hp
  simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
    algHomPoint_asIdeal]
  exact hzero φ hφ

lemma not_dense_range_algHomPoint_of_finite [IsDomain A]
    (hAnotfield : ¬ IsField A) (s : Set (A →ₐ[K] K)) (hs : s.Finite) :
    ¬ Dense (algHomPoint '' s) := by
  classical
  let t := hs.toFinset
  have ht : (t : Set (A →ₐ[K] K)) = s := hs.coe_toFinset
  obtain ⟨f, hf0, hsub⟩ := finite_algHomPoints_subset_zeroLocus hAnotfield t
  have hsubs : algHomPoint '' s ⊆ PrimeSpectrum.zeroLocus {f} := by
    simpa only [ht] using hsub
  intro hd
  have hcl : closure (algHomPoint '' s) = Set.univ := hd.closure_eq
  have hclsub : closure (algHomPoint '' s) ⊆ PrimeSpectrum.zeroLocus {f} :=
    closure_minimal hsubs (PrimeSpectrum.isClosed_zeroLocus {f})
  have hz : PrimeSpectrum.zeroLocus {f} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    have hp : p ∈ closure (algHomPoint '' s) := by rw [hcl]; trivial
    exact hclsub hp
  have hfnil : f ∈ nilradical A :=
    (PrimeSpectrum.zeroLocus_eq_univ_iff {f}).mp hz (by simp)
  have hfz : f = 0 := by
    simpa [nilradical_eq_zero] using hfnil
  exact hf0 hfz

theorem not_zariskiDense_of_finite_good_morphisms
    {K A : Type} [Field K] [CommRing A] [Algebra K A] [IsDomain A]
    {X : Scheme.{0}} (π : X ⟶ Spec (.of K))
    (hAnotfield : ¬ IsField A)
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hbase : j ≫ π = Spec.algebraMap K A)
    [IrreducibleSpace X]
    (E : Set X) (hEclosed : IsClosed E) (hEne : E ≠ Set.univ)
    (hfin : Set.Finite {x : Spec (.of K) ⟶ X |
      x ≫ π = Spec.algebraMap K K ∧ Set.range x ⊆ Eᶜ}) :
    ¬ Dense ((AlgebraPoints (A := A) (K := K))) := by
  classical
  intro hdA
  have hrange : DenseRange j :=
    j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)
  have hdImage : Dense (j '' (AlgebraPoints (A := A) (K := K))) :=
    hrange.dense_image j.continuous hdA
  let goodAlg : Set (A →ₐ[K] K) := {φ | j (algHomPoint φ) ∈ Eᶜ}
  let toMorphism : (A →ₐ[K] K) → (Spec (.of K) ⟶ X) :=
    fun φ => Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j
  have hpoint (φ : A →ₐ[K] K) :
      toMorphism φ (IsLocalRing.closedPoint K) = j (algHomPoint φ) := by
    simp only [toMorphism, Scheme.Hom.comp_apply, Spec.map_apply, algHomPoint] <;> rfl
  have hto (φ : A →ₐ[K] K) (hφ : φ ∈ goodAlg) :
      toMorphism φ ∈ {x : Spec (.of K) ⟶ X |
        x ≫ π = Spec.algebraMap K K ∧ Set.range x ⊆ Eᶜ} := by
    constructor
    · calc
        toMorphism φ ≫ π =
            Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (j ≫ π) := by
          simp only [toMorphism, Category.assoc]
        _ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.algebraMap K A := by
          rw [hbase]
        _ = Spec.algebraMap K K := by
          rw [← Spec.map_comp]
          apply congrArg Spec.map
          ext k
          exact φ.commutes k
    · rintro _ ⟨q, rfl⟩
      have hq : q = IsLocalRing.closedPoint K := Subsingleton.elim _ _
      rw [hq, hpoint]
      exact hφ
  have hgood_fin : goodAlg.Finite := by
    apply Set.Finite.of_finite_image (f := toMorphism) ?_ ?_
    · apply hfin.subset
      rintro x ⟨φ, hφ, rfl⟩
      exact hto φ hφ
    · intro φ hφ ψ hψ h
      have hp : j (algHomPoint φ) = j (algHomPoint ψ) := by
        have h' := congrArg (fun f : Spec (.of K) ⟶ X =>
          f (IsLocalRing.closedPoint K)) h
        rw [hpoint φ, hpoint ψ] at h'
        exact h'
      exact algHomPoint_injective (j.isOpenEmbedding.injective hp)
  let goodImage : Set X :=
    (fun φ => toMorphism φ (IsLocalRing.closedPoint K)) '' goodAlg
  have hgoodImage : goodImage = (j '' (AlgebraPoints (A := A) (K := K))) ∩ Eᶜ := by
    ext p
    constructor
    · rintro ⟨φ, hφ, hp⟩
      have hp' : p = j (algHomPoint φ) := hp.symm.trans (hpoint φ)
      refine ⟨?_, ?_⟩
      · rw [hp']
        exact ⟨algHomPoint φ, ⟨φ, rfl⟩, rfl⟩
      · rwa [hp']
    · rintro ⟨⟨q, ⟨φ, rfl⟩, hp⟩, hgood⟩
      refine ⟨φ, ?_, ?_⟩
      · change j (algHomPoint φ) ∈ Eᶜ
        rwa [hp]
      · exact (hpoint φ).trans hp
  have hEcomp_nonempty : Eᶜ.Nonempty := Set.nonempty_compl.mpr hEne
  have hEcomp_dense : Dense Eᶜ :=
    hEclosed.isOpen_compl.dense hEcomp_nonempty
  have hgood_dense : Dense goodImage := by
    rw [hgoodImage]
    exact hdImage.inter_of_isOpen_right hEcomp_dense hEclosed.isOpen_compl
  have hpre : j ⁻¹' goodImage = algHomPoint '' goodAlg := by
    ext p
    constructor
    · rintro ⟨φ, hφ, hp⟩
      refine ⟨φ, hφ, ?_⟩
      apply j.isOpenEmbedding.injective
      exact (hpoint φ).symm.trans hp
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨φ, hφ, hpoint φ⟩
  have hdenseA : Dense (algHomPoint '' goodAlg) := by
    rw [← hpre]
    exact hgood_dense.preimage j.isOpenEmbedding.isOpenMap
  exact not_dense_range_algHomPoint_of_finite hAnotfield goodAlg hgood_fin hdenseA

end BombieriLangTransfer
