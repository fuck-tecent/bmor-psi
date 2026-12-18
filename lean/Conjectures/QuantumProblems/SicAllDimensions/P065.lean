import Conjectures.QuantumProblems.SicAllDimensions.P005
import Conjectures.QuantumProblems.SicAllDimensions.P062
import Conjectures.QuantumProblems.SicAllDimensions.P063
import Conjectures.QuantumProblems.SicAllDimensions.P064

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace SIC.InfinitePlace SIC.LiesOverCompat
universe u v
namespace SIC.IdeleClassGroup
theorem card_normQuotient_dvd_prime_of_roots
    (p : ℕ) [Fact p.Prime] (K : Type u) (L : Type v)
    [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (hdegree : Module.finrank K L = p)
    (h : ∀ (E M : Type v) [Field E] [Field M] [NumberField E] [NumberField M]
      [Algebra E M] [IsGalois E M],
      (∃ ζ : E, IsPrimitiveRoot ζ p) → Module.finrank E M = p →
      Nat.card (NumberField.IdeleClassGroup (𝓞 E) E ⧸ (norm (K := E) (L := M)).range) ∣ p) :
    Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := L)).range) ∣ p := by
  let E := CyclotomicBaseChange.base p K L
  let M := CyclotomicField p L
  have hindex := h E M
    ⟨CyclotomicBaseChange.primitiveRoot p K L, CyclotomicBaseChange.primitiveRoot_spec p K L⟩
    (CyclotomicBaseChange.finrank_extension p K L hdegree)
  refine (card_normQuotient_dvd_of_coprime (K := K) (L := L) (E := E) (M := M) ?_).trans hindex
  rw [hdegree]
  exact CyclotomicBaseChange.coprime_finrank_base p K L
end SIC.IdeleClassGroup
namespace SIC.IdeleGroup
variable {K : Type*} [Field K] [NumberField K]
private theorem exists_kummer_support (p : ℕ) [NeZero p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (E : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K E] [IsGalois K E] [IsCyclic (E ≃ₐ[K] E)]
    (hdegree : Module.finrank K E = p) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → v ∈ S) ∧
      Function.Surjective (sIdealClass (K := K) (L := K) S) ∧ E ≤ sUnitKummer K p S := by
  classical
  obtain ⟨S₀, _, hdiv, hclass⟩ :=
    exists_support_sIdealClass (K := K) (L := K) p ∅
  obtain ⟨S, hS, hE⟩ := exists_le_sUnitKummer p hζ E hdegree S₀
  refine ⟨S, ?_, ?_, hE⟩
  · intro v hp
    exact hS (by simpa only [FinitePlace.placesAbove_self] using hdiv v hp)
  · rw [FinitePlace.placesAbove_self] at hclass
    exact sIdealClass_surjective_mono hS hclass
private theorem ramificationIdx_intermediate_sUnitKummer (p : ℕ) [NeZero p]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (L : IntermediateField K (sUnitKummer K p S))
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S)
    (w : FinitePlace.PrimeAbove (L := L) v) :
    (FinitePlace.PrimeAbove.place v w).asIdeal.ramificationIdx (𝓞 K) = 1 := by
  let q := FinitePlace.PrimeAbove.place v w
  obtain ⟨u⟩ := (inferInstance : Nonempty (FinitePlace.PrimeAbove (L := sUnitKummer K p S) q))
  let Q := FinitePlace.PrimeAbove.place q u
  have : Q.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans Q.asIdeal q.asIdeal v.asIdeal
  have hQ := ramificationIdx_sUnitKummer S v hv (fun hp => hv (hS v hp)) Q
  exact Nat.eq_one_of_dvd_one (hQ ▸ Ideal.ramificationIdx_below_dvd q.asIdeal Q.asIdeal)
open scoped Classical in
private theorem index_principal_powerSubgroup (p : ℕ) [NeZero p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hST : Disjoint S T)
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S))
    (hlocal : Function.Surjective (sUnitsToLocalPowers p S T hST))
    (hcard : S.card + Nat.card (InfinitePlace K) = T.card + 1) :
    (powerSubgroup p S T ⊔ NumberField.IdeleGroup.principalSubgroup (𝓞 K) K).index = p := by
  have hidx := index_powerSubgroup_sup_principal_mul hζ (NeZero.pos p) S T
    hST hS hclass hlocal
  rw [hcard, pow_succ, mul_comm (p ^ T.card) p] at hidx
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (NeZero.pos p) _) hidx
private theorem norm_index_dvd_of_kummer (p : ℕ) [Fact p.Prime] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hclass : Function.Surjective (sIdealClass (K := K) (L := K) S))
    (L : IntermediateField K (sUnitKummer K p S)) (hdegree : Module.finrank K L = p) :
    Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸
      (IdeleClassGroup.norm (K := K) (L := L)).range) ∣ p := by
  let : IsAbelianGalois K (sUnitKummer K p S) :=
    sUnitKummer_isAbelianGalois hζ (NeZero.pos p) S
  obtain ⟨B⟩ := exists_frobeniusBasis_sUnitKummer p hζ S hS L
  have hlocal := B.sUnitsToLocalPowers_surjective hζ hS
  have hdegrees := Module.finrank_mul_finrank K L (sUnitKummer K p S)
  rw [hdegree, ← B.card, finrank_sUnitKummer_eq_pow hζ (NeZero.pos p) S] at hdegrees
  have hcard : S.card + Nat.card (InfinitePlace K) = B.basePrimes.card + 1 := by
    rw [B.card_basePrimes]
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    simpa only [pow_succ'] using hdegrees.symm
  have hidx := index_principal_powerSubgroup p hζ S B.basePrimes
    B.disjoint_basePrimes.symm hS hclass hlocal hcard
  have hnorm := powerSubgroup_le_range_norm (L := L) p S B.basePrimes
    (by rw [hdegree]) (ramificationIdx_intermediate_sUnitKummer p S hS L) B.split_of_mem_basePrimes
  have hle : powerSubgroup p S B.basePrimes ⊔
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ≤
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ (norm (K := K) (L := L)).range :=
    sup_le (hnorm.trans le_sup_right) le_sup_left
  have hdiv := Subgroup.index_dvd_of_le hle
  rw [hidx] at hdiv
  rw [← Nat.card_congr (IdeleClassGroup.normResidueEquiv (K := K) (L := L)).toEquiv]
  exact hdiv
end SIC.IdeleGroup
namespace SIC.IdeleClassGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]
private theorem norm_index_dvd_of_roots
    (p : ℕ) [Fact p.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (hdegree : Module.finrank K L = p) :
    Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := L)).range) ∣ p := by
  let : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card
    (p := p) (by rw [IsGalois.card_aut_eq_finrank, hdegree])
  let f : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E := f.fieldRange
  let e : L ≃ₐ[K] E := f.equivFieldRange
  let : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  let : IsGalois K E := IsGalois.of_algEquiv e
  let : IsCyclic (E ≃ₐ[K] E) :=
    isCyclic_of_surjective e.autCongr.toMonoidHom e.autCongr.surjective
  have hEdegree : Module.finrank K E = p := e.toLinearEquiv.finrank_eq.symm.trans hdegree
  obtain ⟨S, hS, hclass, hE⟩ := IdeleGroup.exists_kummer_support p hζ E hEdegree
  let E' := IntermediateField.restrict hE
  let e' : L ≃ₐ[K] E' := e.trans (IntermediateField.restrictAlgEquiv hE)
  have hdegree' : Module.finrank K E' = p := e'.toLinearEquiv.finrank_eq.symm.trans hdegree
  rw [range_norm_congr e']
  exact IdeleGroup.norm_index_dvd_of_kummer p hζ S hS hclass E' hdegree'
theorem secondInequality_of_prime_degree (p : ℕ) [Fact p.Prime]
    (hdegree : Module.finrank K L = p) :
    Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := L)).range) ∣ p := by
  apply card_normQuotient_dvd_prime_of_roots p K L hdegree
  intro E M _ _ _ _ _ _ hroot hdeg
  obtain ⟨ζ, hζ⟩ := hroot
  exact norm_index_dvd_of_roots p hζ hdeg
end SIC.IdeleClassGroup
namespace SIC.IdeleClassGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
theorem secondInequality_of_isAbelianGalois [IsAbelianGalois K L] :
    Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := L)).range) ∣
      Module.finrank K L := by
  classical
  apply IsAbelianGalois.induction_finrank_prime (K := K)
    (P := fun F [Field F] [Algebra K F] [FiniteDimensional K F] =>
      letI : NumberField F := NumberField.of_module_finite K F
      Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸
        (norm (K := K) (L := F)).range) ∣ Module.finrank K F) (L := L)
  · intro F _ _ _ _
    refine (letI : NumberField F := NumberField.of_module_finite K F; ?_)
    intro hdegree
    have htriv : ∀ x : NumberField.IdeleClassGroup (𝓞 K) K ⧸
        (norm (K := K) (L := F)).range, x = 1 := by
      intro x
      simpa only [hdegree, pow_one] using normQuotient_pow_finrank_eq_one (K := K) (L := F) x
    have hcard : Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸
        (norm (K := K) (L := F)).range) = 1 :=
      Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun x y => (htriv x).trans (htriv y).symm⟩, ⟨1⟩⟩
    simp [hdegree, hcard]
  · intro F _ _ _ _
    refine (letI : NumberField F := NumberField.of_module_finite K F; ?_)
    intro E hprime hbase
    have : Fact (Module.finrank E F).Prime := ⟨hprime⟩
    have htop := secondInequality_of_prime_degree (K := E) (L := F)
      (Module.finrank E F) rfl
    have htower := card_normQuotient_dvd_mul (K := K) (L := E) (M := F)
    exact htower.trans ((mul_dvd_mul hbase htop).trans
      (dvd_of_eq (Module.finrank_mul_finrank K E F)))
theorem card_normQuotient_eq_finrank [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] :
    Nat.card (NumberField.IdeleClassGroup (𝓞 K) K ⧸ (norm (K := K) (L := L)).range) =
      Module.finrank K L := by
  have : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L
  exact Nat.le_antisymm
    (Nat.le_of_dvd Module.finrank_pos (secondInequality_of_isAbelianGalois (K := K) (L := L)))
    (firstInequality (K := K) (L := L))
end SIC.IdeleClassGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped nonZeroDivisors
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
section Abelian
variable [IsAbelianGalois K L]
theorem artinMap_toFractionalIdeal_norm (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : FinitePlace.ramifiedSet K L ⊆ S)
    (z : NumberField.IdeleGroup (𝓞 L) L) :
    artinMap L S (toFractionalIdeal (norm (K := K) (L := L) z)) = 1 := by
  rw [toFractionalIdeal_norm]
  exact artinMap_relNorm S hS _
theorem exists_mem_congruentSubgroup_artinMap_eq (m : Ideal (𝓞 K))
    (hS : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m)
    (g : L ≃ₐ[K] L) :
    ∃ y ∈ congruentSubgroup Set.univ m,
      artinMap L (FinitePlace.modulusSupport m) (toFractionalIdeal y) = g := by
  obtain ⟨J, hJ, hg⟩ := exists_mem_primeTo_artinMap_eq (L := L)
    (FinitePlace.modulusSupport m) hS g
  refine ⟨ofFractionalIdeal J, ofFractionalIdeal_mem_congruentSubgroup Set.univ m hJ, ?_⟩
  simpa only [toFractionalIdeal_ofFractionalIdeal] using hg
end Abelian
section Comparison
variable [IsAbelianGalois K L]
private theorem relIndex_artinKernel_eq_normResidues [IsCyclic (L ≃ₐ[K] L)]
    (m : Ideal (𝓞 K))
    (hS : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m) :
    (congruentSubgroup Set.univ m ⊓
      ((artinMap L (FinitePlace.modulusSupport m)).comp toFractionalIdeal).ker).relIndex
        (congruentSubgroup Set.univ m) =
      (congruentSubgroup Set.univ m ⊓ (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range)).relIndex (congruentSubgroup Set.univ m) := by
  let H := congruentSubgroup Set.univ m
  let f := (artinMap L (FinitePlace.modulusSupport m)).comp toFractionalIdeal
  have hmap : H.map f = ⊤ := by
    apply eq_top_iff.mpr
    intro g _
    obtain ⟨y, hy, hgy⟩ := exists_mem_congruentSubgroup_artinMap_eq m hS g
    exact ⟨y, hy, hgy⟩
  change (H ⊓ f.ker).relIndex H = _
  rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_ker, hmap]
  rw [relIndex_congruentSubgroup_inf, IdeleClassGroup.card_normQuotient_eq_finrank,
    ← IsGalois.card_aut_eq_finrank K L]
  simp
private theorem artinKernel_eq_normResidues_of_le [IsCyclic (L ≃ₐ[K] L)]
    (m : Ideal (𝓞 K))
    (hS : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m)
    (hle : congruentSubgroup Set.univ m ⊓
        ((artinMap L (FinitePlace.modulusSupport m)).comp toFractionalIdeal).ker ≤
      congruentSubgroup Set.univ m ⊓ (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range)) :
    congruentSubgroup Set.univ m ⊓
        ((artinMap L (FinitePlace.modulusSupport m)).comp toFractionalIdeal).ker =
      congruentSubgroup Set.univ m ⊓ (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range) := by
  let H := congruentSubgroup Set.univ m
  let A := H ⊓ ((artinMap L (FinitePlace.modulusSupport m)).comp toFractionalIdeal).ker
  let B := H ⊓ (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
    (norm (K := K) (L := L)).range)
  have heq : A.relIndex H = B.relIndex H :=
    relIndex_artinKernel_eq_normResidues m hS
  have hpos : 0 < B.relIndex H := by
    change (congruentSubgroup Set.univ m ⊓ _).relIndex (congruentSubgroup Set.univ m) > 0
    rw [relIndex_congruentSubgroup_inf, IdeleClassGroup.card_normQuotient_eq_finrank]
    exact Module.finrank_pos
  exact SIC.Subgroup.eq_of_le_of_relIndex_eq A B H hle inf_le_left heq
    (Nat.ne_of_gt hpos)
omit [IsAbelianGalois K L] in
private theorem exists_principal_norm_factors_congruent (m : Ideal (𝓞 K))
    {x : NumberField.IdeleGroup (𝓞 K) K}
    (hx : x ∈ congruentSubgroup Set.univ m ⊓
      (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range)) :
    ∃ (a : Kˣ) (z : NumberField.IdeleGroup (𝓞 L) L),
      NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈ congruentSubgroup Set.univ m ∧
      norm (K := K) (L := L) z ∈ congruentSubgroup Set.univ m ∧
      x = NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a * norm (K := K) (L := L) z := by
  let H := congruentSubgroup Set.univ m
  let P := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K
  obtain ⟨p, hp, n, hn, hpn⟩ := Subgroup.mem_sup.mp hx.2
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨z, rfl⟩ := hn
  obtain ⟨b, hb⟩ := exists_norm_mul_mem_congruentSubgroup (K := K) (L := L) m z
  let t := norm (K := K) (L := L) (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b * z)
  let q := x * t⁻¹
  have hqH : q ∈ H := H.mul_mem hx.1 (H.inv_mem hb)
  have hbP : norm (K := K) (L := L) (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b) ∈ P :=
    principalSubgroup_le_comap_norm (K := K) (L := L) ⟨b, rfl⟩
  have hqeq : q = NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a *
      (norm (K := K) (L := L) (NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b))⁻¹ := by
    dsimp [q, t]
    rw [← hpn, map_mul]
    simp [mul_assoc, mul_comm]
  have hqP : q ∈ P := by
    rw [hqeq]
    exact P.mul_mem ⟨a, rfl⟩ (P.inv_mem hbP)
  obtain ⟨c, hc⟩ := hqP
  have hcH : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K c ∈ H := by
    rw [hc]
    exact hqH
  refine ⟨c, NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b * z, hcH, hb, ?_⟩
  have hxt : q * t = x := by simp [q, mul_assoc]
  rw [← hc] at hxt
  exact hxt.symm
private theorem normResidues_eq_artinKernel_of_le (m : Ideal (𝓞 K))
    (hS : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m)
    (hle : congruentSubgroup Set.univ m ⊓
        (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
          (norm (K := K) (L := L)).range) ≤
      congruentSubgroup Set.univ m ⊓
        ((artinMap L (FinitePlace.modulusSupport m)).comp toFractionalIdeal).ker) :
    congruentSubgroup Set.univ m ⊓
        (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
          (norm (K := K) (L := L)).range) =
      congruentSubgroup Set.univ m ⊓
        ((artinMap L (FinitePlace.modulusSupport m)).comp toFractionalIdeal).ker := by
  let H := congruentSubgroup Set.univ m
  let P := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K
  let C := P ⊔ (norm (K := K) (L := L)).range
  let f := (artinMap L (FinitePlace.modulusSupport m)).comp toFractionalIdeal
  have hAindex : (H ⊓ f.ker).relIndex H = Module.finrank K L := by
    have hmap : H.map f = ⊤ := by
      apply eq_top_iff.mpr
      intro g _
      obtain ⟨y, hy, hgy⟩ := exists_mem_congruentSubgroup_artinMap_eq m hS g
      exact ⟨y, hy, hgy⟩
    rw [Subgroup.inf_relIndex_left, Subgroup.relIndex_ker, hmap,
      Subgroup.card_top, IsGalois.card_aut_eq_finrank]
  have hBindex : (H ⊓ C).relIndex H ∣ Module.finrank K L := by
    rw [relIndex_congruentSubgroup_inf]
    exact IdeleClassGroup.secondInequality_of_isAbelianGalois
  have hindex : (H ⊓ f.ker).relIndex H = (H ⊓ C).relIndex H := by
    apply Nat.dvd_antisymm
    · exact Subgroup.relIndex_dvd_of_le_left H hle
    · rw [hAindex]
      exact hBindex
  have hpos : (H ⊓ f.ker).relIndex H ≠ 0 := by
    rw [hAindex]
    exact (Module.finrank_pos (R := K) (M := L)).ne'
  exact SIC.Subgroup.eq_of_le_of_relIndex_eq (H ⊓ C) (H ⊓ f.ker)
    H hle inf_le_left hindex.symm hpos
theorem artinMap_eq_one_iff_of_principal (m : Ideal (𝓞 K))
    (hS : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m)
    (hprin : ∀ a : Kˣ, NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈
      congruentSubgroup Set.univ m →
      artinMap L (FinitePlace.modulusSupport m) (toPrincipalIdeal (𝓞 K) K a) = 1)
    {y : NumberField.IdeleGroup (𝓞 K) K} (hy : y ∈ congruentSubgroup Set.univ m) :
    artinMap L (FinitePlace.modulusSupport m) (toFractionalIdeal y) = 1 ↔
      y ∈ NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ (norm (K := K) (L := L)).range := by
  let H := congruentSubgroup Set.univ m
  let P := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K
  let C := P ⊔ (norm (K := K) (L := L)).range
  let f := (artinMap L (FinitePlace.modulusSupport m)).comp toFractionalIdeal
  have hle : H ⊓ C ≤ H ⊓ f.ker := by
    intro x hx
    obtain ⟨a, z, ha, hz, hfac⟩ :=
      exists_principal_norm_factors_congruent (K := K) (L := L) m hx
    have haF : f (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a) = 1 := by
      change artinMap L (FinitePlace.modulusSupport m)
        (toFractionalIdeal (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a)) = 1
      rw [IdeleGroup.toFractionalIdeal_unitEmbedding]
      exact hprin a ha
    have hzF : f (norm (K := K) (L := L) z) = 1 :=
      artinMap_toFractionalIdeal_norm (K := K) (L := L)
        (FinitePlace.modulusSupport m) hS z
    have hxF : f x = 1 := by
      rw [hfac, map_mul, haF, hzF, one_mul]
    exact ⟨hx.1, hxF⟩
  have heq := normResidues_eq_artinKernel_of_le m hS hle
  constructor
  · intro h
    exact (heq.symm.le ⟨hy, h⟩).2
  · intro h
    exact (heq.le ⟨hy, h⟩).2
variable [IsCyclic (L ≃ₐ[K] L)]
theorem artinMap_toPrincipalIdeal_eq_one_of_le (m : Ideal (𝓞 K))
    (hS : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m)
    (hker : ∀ y ∈ congruentSubgroup Set.univ m,
      artinMap L (FinitePlace.modulusSupport m) (toFractionalIdeal y) = 1 →
        y ∈ NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ (norm (K := K) (L := L)).range)
    (a : Kˣ) (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈ congruentSubgroup Set.univ m) :
    artinMap L (FinitePlace.modulusSupport m) (toPrincipalIdeal (𝓞 K) K a) = 1 := by
  let H := congruentSubgroup Set.univ m
  let f := (artinMap L (FinitePlace.modulusSupport m)).comp toFractionalIdeal
  let C := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
    (norm (K := K) (L := L)).range
  have hle : H ⊓ f.ker ≤ H ⊓ C := by
    intro y hy
    exact ⟨hy.1, hker y hy.1 hy.2⟩
  have heq := artinKernel_eq_normResidues_of_le m hS hle
  change H ⊓ f.ker = H ⊓ C at heq
  have hp : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈ C :=
    (le_sup_left : NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ≤ C) ⟨a, rfl⟩
  have hmem : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈ H ⊓ f.ker :=
    heq.symm ▸ ⟨ha, hp⟩
  have hf := hmem.2
  change artinMap L (FinitePlace.modulusSupport m)
    (toFractionalIdeal (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a)) = 1 at hf
  rwa [IdeleGroup.toFractionalIdeal_unitEmbedding] at hf
end Comparison
end SIC.IdeleGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped nonZeroDivisors
namespace SIC
variable {K L Ω : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field Ω] [NumberField Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
private theorem exists_modulus_support_eq_placesAbove {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [NumberField Ω] [Algebra K Ω]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {M : ℕ} [NeZero M]
    (hMS : ∀ v : HeightOneSpectrum (𝓞 K), (M : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (E : IntermediateField K Ω) :
    ∃ m : Ideal (𝓞 E), m ≠ ⊥ ∧
      FinitePlace.modulusSupport m = FinitePlace.placesAbove (K := K) (L := E) S ∧
      m ≤ Ideal.span {(M : 𝓞 E)} := by
  let SE := FinitePlace.placesAbove (K := K) (L := E) S
  let P : Ideal (𝓞 E) := ∏ v ∈ SE, v.asIdeal
  let m := Ideal.span {(M : 𝓞 E)} * P
  have hP0 : P ≠ ⊥ := FinitePlace.prod_asIdeal_ne_bot SE
  have hM0 : (M : 𝓞 E) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  have hspan0 : Ideal.span {(M : 𝓞 E)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hM0
  have hm0 : m ≠ ⊥ := mul_ne_zero hspan0 hP0
  have hMmem (v : HeightOneSpectrum (𝓞 E)) (hv : (M : 𝓞 E) ∈ v.asIdeal) : v ∈ SE := by
    apply (FinitePlace.mem_placesAbove S v).2
    apply hMS
    change (M : 𝓞 K) ∈ v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 E))
    simpa only [Ideal.mem_comap, map_natCast] using hv
  have hsupport : FinitePlace.modulusSupport m = SE := by
    classical
    have hspan : FinitePlace.modulusSupport (Ideal.span {(M : 𝓞 E)}) ⊆ SE := by
      intro w hw
      exact hMmem w ((Ideal.span_singleton_le_iff_mem _).mp
        ((FinitePlace.mem_modulusSupport_iff_le hspan0).mp hw))
    change FinitePlace.modulusSupport (Ideal.span {(M : 𝓞 E)} *
      ∏ v ∈ SE, v.asIdeal) = SE
    rw [FinitePlace.modulusSupport_mul_prod_asIdeal hspan0 SE]
    exact Finset.union_eq_right.mpr hspan
  exact ⟨m, hm0, hsupport, Ideal.mul_le_left⟩
private theorem artinMap_mem_fixing_compositum {K L Ω : Type*}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field Ω] [NumberField Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [IsAbelianGalois K L] [IsAbelianGalois K Ω]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hΩ : FinitePlace.ramifiedSet K Ω ⊆ S)
    (E : IntermediateField K Ω) (A : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (hArt : artinMap L S (FractionalIdeal.relNorm K A) = 1) :
    let F := (IsScalarTower.toAlgHom K L Ω).fieldRange
    let T := IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)
    artinMap Ω (FinitePlace.placesAbove (K := K) (L := E) S) A ∈ T.fixingSubgroup := by
  let F := (IsScalarTower.toAlgHom K L Ω).fieldRange
  let T₀ := E ⊔ F
  let T : IntermediateField E Ω := IntermediateField.extendScalars (le_sup_left : E ≤ T₀)
  let SE := FinitePlace.placesAbove (K := K) (L := E) S
  let σ : Ω ≃ₐ[E] Ω := artinMap Ω SE A
  have hσL : (σ.restrictScalars K).restrictNormal L = 1 := by
    change ((artinMap Ω SE A).restrictScalars K).restrictNormal L = 1
    rw [artinMap_restrictScalars S hΩ E A,
      artinMap_restrictNormal S hΩ L (FractionalIdeal.relNorm K A)]
    exact hArt
  have hσF : σ.restrictScalars K ∈ F.fixingSubgroup := by
    change σ.restrictScalars K ∈
      (IsScalarTower.toAlgHom K L Ω).fieldRange.fixingSubgroup
    rw [← AlgEquiv.ker_restrictNormalHom (F := K) (K₁ := Ω) L]
    exact MonoidHom.mem_ker.mpr hσL
  have hσE : σ.restrictScalars K ∈ E.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff E _).2
    intro x hx
    let y : E := ⟨x, hx⟩
    change σ (y : Ω) = (y : Ω)
    exact σ.commutes y
  have hσT₀ : σ.restrictScalars K ∈ T₀.fixingSubgroup := by
    change σ.restrictScalars K ∈ (E ⊔ F).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨hσE, hσF⟩
  apply (IntermediateField.mem_fixingSubgroup_iff T σ).2
  intro x hx
  have hx₀ : x ∈ T₀ := hx
  have hfix := (IntermediateField.mem_fixingSubgroup_iff T₀ (σ.restrictScalars K)).1
    hσT₀ x hx₀
  simpa only [AlgEquiv.restrictScalars_apply] using hfix
private theorem IdeleGroup.norm_mem_principal_sup_range_of_algHom
    {K E L T : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field T] [NumberField T]
    [Algebra K E] [Algebra K L] [Algebra K T] [Algebra E T] [IsScalarTower K E T]
    (f : L →ₐ[K] T) {y : NumberField.IdeleGroup (𝓞 E) E}
    (hy : y ∈ NumberField.IdeleGroup.principalSubgroup (𝓞 E) E ⊔
      (norm (K := E) (L := T)).range) :
    norm (K := K) (L := E) y ∈ NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
      (norm (K := K) (L := L)).range := by
  obtain ⟨p, hp, n, hn, hpn⟩ := Subgroup.mem_sup.mp hy
  obtain ⟨z, rfl⟩ := hn
  have hpK : norm (K := K) (L := E) p ∈
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K :=
    principalSubgroup_le_comap_norm hp
  have hnK : norm (K := K) (L := E) (norm (K := E) (L := T) z) ∈
      (norm (K := K) (L := L)).range := by
    rw [norm_norm (K := K) (L := E) (M := T) z]
    exact range_norm_le_of_algHom f ⟨z, rfl⟩
  rw [← hpn, map_mul]
  exact Subgroup.mem_sup.mpr ⟨_, hpK, _, hnK, rfl⟩
private theorem compositum_le_adjoin {K L Ω : Type*} [Field K] [Field L] [Algebra K L]
    [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    (E : IntermediateField K Ω) {ζ : Ω}
    (hE : (IsScalarTower.toAlgHom K L Ω).fieldRange ≤
      E ⊔ IntermediateField.adjoin K {ζ}) :
    IntermediateField.extendScalars
      (le_sup_left : E ≤ E ⊔ (IsScalarTower.toAlgHom K L Ω).fieldRange) ≤
      IntermediateField.adjoin E {ζ} := by
  change E ⊔ (IsScalarTower.toAlgHom K L Ω).fieldRange ≤
    (IntermediateField.adjoin E {ζ}).restrictScalars K
  rw [IntermediateField.restrictScalars_adjoin_eq_sup K E {ζ}]
  exact sup_le le_sup_left hE
theorem IdeleGroup.norm_ofFractionalIdeal_mem_of_le_sup_adjoin [IsAbelianGalois K L]
    [IsAbelianGalois K Ω] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hΩ : FinitePlace.ramifiedSet K Ω ⊆ S)
    {M : ℕ} [NeZero M] (hMS : ∀ v : HeightOneSpectrum (𝓞 K), (M : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ M) (E : IntermediateField K Ω)
    (hE : (IsScalarTower.toAlgHom K L Ω).fieldRange ≤ E ⊔ IntermediateField.adjoin K {ζ})
    {A : (FractionalIdeal (𝓞 E)⁰ E)ˣ}
    (hA : A ∈ FractionalIdeal.primeTo E (FinitePlace.placesAbove (K := K) (L := E) S))
    (hArt : artinMap L S (FractionalIdeal.relNorm K A) = 1) :
    IdeleGroup.norm (K := K) (L := E) (IdeleGroup.ofFractionalIdeal A) ∈
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (IdeleGroup.norm (K := K) (L := L)).range := by
  let F := (IsScalarTower.toAlgHom K L Ω).fieldRange
  let T₀ := E ⊔ F
  let T : IntermediateField E Ω := IntermediateField.extendScalars (le_sup_left : E ≤ T₀)
  have hTC : T ≤ IntermediateField.adjoin E {ζ} := compositum_le_adjoin E hE
  obtain ⟨m, hm0, hmSupport, hmM⟩ := exists_modulus_support_eq_placesAbove S hMS E
  let SE := FinitePlace.placesAbove (K := K) (L := E) S
  have hramEm : FinitePlace.ramifiedSet E Ω ⊆ FinitePlace.modulusSupport m := by
    rw [hmSupport]
    exact FinitePlace.ramificationIdx_above_eq_one S hΩ
  have hramT := FinitePlace.ramificationIdx_below_eq_one (L := T)
    (FinitePlace.modulusSupport m) hramEm
  have hprin (a : Eˣ)
      (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 E) E a ∈
        IdeleGroup.congruentSubgroup Set.univ m) :
      artinMap T (FinitePlace.modulusSupport m) (toPrincipalIdeal (𝓞 E) E a) = 1 :=
    artinMap_principal_eq_one_of_le_adjoin hζ m hm0 hmM hramEm T hTC a ha
  have hArtT : artinMap T SE A = 1 :=
    (artinMap_eq_one_iff_mem_fixingSubgroup SE
      (FinitePlace.ramificationIdx_above_eq_one S hΩ) T A).mpr
      (artinMap_mem_fixing_compositum S hΩ E A hArt)
  have hy : IdeleGroup.ofFractionalIdeal A ∈
      NumberField.IdeleGroup.principalSubgroup (𝓞 E) E ⊔
        (IdeleGroup.norm (K := E) (L := T)).range := by
    apply (IdeleGroup.artinMap_eq_one_iff_of_principal m hramT hprin
      (IdeleGroup.ofFractionalIdeal_mem_congruentSubgroup Set.univ m (by
        rw [hmSupport]
        exact hA))).mp
    simpa only [IdeleGroup.toFractionalIdeal_ofFractionalIdeal, hmSupport] using hArtT
  let f : L →ₐ[K] T :=
    (IntermediateField.inclusion (le_sup_right : F ≤ T₀)).comp
      (IsScalarTower.toAlgHom K L Ω).rangeRestrict
  exact IdeleGroup.norm_mem_principal_sup_range_of_algHom f hy
theorem exists_relNorm_eq_of_mem_fixingSubgroup [IsAbelianGalois K Ω]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hΩ : FinitePlace.ramifiedSet K Ω ⊆ S)
    {ι : Type*} (T : Finset ι) (E : ι → IntermediateField K Ω) (g : Ω ≃ₐ[K] Ω)
    (hg : ∀ i ∈ T, g ∈ (E i).fixingSubgroup) :
    ∃ b : (FractionalIdeal (𝓞 K)⁰ K)ˣ, b ∈ FractionalIdeal.primeTo K S ∧
      artinMap Ω S b = g ∧ ∀ i ∈ T, ∃ B : (FractionalIdeal (𝓞 (E i))⁰ (E i))ˣ,
        B ∈ FractionalIdeal.primeTo (E i) (FinitePlace.placesAbove (K := K) (L := E i) S) ∧
          FractionalIdeal.relNorm K B = b := by
  let F : IntermediateField K Ω := ⨆ i : T, E i.1
  have hgF : g ∈ F.fixingSubgroup := by
    have hle : F ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      dsimp [F]
      refine iSup_le fun i => ?_
      exact (IntermediateField.le_iff_le _ _).2 (Subgroup.zpowers_le.mpr (hg i.1 i.2))
    exact ((IntermediateField.le_iff_le _ _).1 hle) (Subgroup.mem_zpowers g)
  let gF : Ω ≃ₐ[F] Ω := F.fixingSubgroupEquiv ⟨g, hgF⟩
  have hramF := FinitePlace.ramificationIdx_above_eq_one (L := F) S hΩ
  obtain ⟨B, hB, hArt⟩ := exists_mem_primeTo_artinMap_eq
    (K := F) (L := Ω) (FinitePlace.placesAbove (K := K) (L := F) S) hramF gF
  refine ⟨FractionalIdeal.relNorm K B, FractionalIdeal.relNorm_mem_primeTo S hB, ?_, ?_⟩
  · rw [← artinMap_restrictScalars (L := Ω) S hΩ F B, hArt]
    rfl
  · intro i hi
    have hiF : E i ≤ F := le_iSup (fun j : T => E j.1) ⟨i, hi⟩
    let _ : Algebra (E i) F := (IntermediateField.inclusion hiF).toAlgebra
    have : IsScalarTower K (E i) F := IsScalarTower.of_algebraMap_eq' rfl
    have hplaces : FinitePlace.placesAbove (K := E i) (L := F)
        (FinitePlace.placesAbove (K := K) (L := E i) S) =
        FinitePlace.placesAbove (K := K) (L := F) S := by
      ext w
      simp only [FinitePlace.mem_placesAbove, FinitePlace.below_below (K := K) (L := E i)]
    have hBF : B ∈ FractionalIdeal.primeTo F
        (FinitePlace.placesAbove (K := E i) (L := F)
          (FinitePlace.placesAbove (K := K) (L := E i) S)) := by
      rw [hplaces]
      exact hB
    exact ⟨FractionalIdeal.relNorm (E i) B,
      FractionalIdeal.relNorm_mem_primeTo _ hBF,
      FractionalIdeal.relNorm_relNorm B⟩
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped nonZeroDivisors
namespace SIC.IdeleGroup
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
private theorem exists_auxiliaryModulus (T : Finset (HeightOneSpectrum (𝓞 K)))
    {n : ℕ} (hn : 0 < n) :
    ∃ M : ℕ, 0 < M ∧ IsCoprime (NumberField.discr L) (M : ℤ) ∧
      (∀ p ∈ T, (M : 𝓞 K) ∉ p.asIdeal) ∧
      ∃ t : (ZMod M)ˣ,
        ∀ p ∈ T, IsIndependentResidue n (Ideal.absNorm p.asIdeal) t := by
  let N := (NumberField.discr L).natAbs * ∏ p ∈ T, Ideal.absNorm p.asIdeal
  have hN : N ≠ 0 := by
    apply mul_ne_zero
    · exact Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L)
    · exact (Finset.prod_pos (fun p _ ↦
        lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm p))).ne'
  obtain ⟨M, hM, hcop, t, hind⟩ := exists_isIndependentResidue_of_finset T
    (fun p _ ↦ HeightOneSpectrum.one_lt_absNorm p) hn hN
  have hdiscr : IsCoprime (NumberField.discr L) (M : ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast] using
      (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) hcop).symm
  have hMnot (p : HeightOneSpectrum (𝓞 K)) (hp : p ∈ T) : (M : 𝓞 K) ∉ p.asIdeal := by
    have hpdiv : Ideal.absNorm p.asIdeal ∣ N := by
      change Ideal.absNorm p.asIdeal ∣
        (NumberField.discr L).natAbs * ∏ q ∈ T, Ideal.absNorm q.asIdeal
      exact dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun q : HeightOneSpectrum (𝓞 K) ↦
          Ideal.absNorm q.asIdeal) hp) (NumberField.discr L).natAbs
    have hpnorm : (Ideal.absNorm p.asIdeal).Coprime M :=
      (Nat.Coprime.of_dvd_right hpdiv hcop).symm
    exact (absNorm_coprime_iff_natCast_notMem p).mp hpnorm
  exact ⟨M, hM, hdiscr, hMnot, t, hind⟩
variable [Algebra K L]
private theorem exists_enlargedSupport {M : ℕ} [NeZero M] (m : Ideal (𝓞 K))
    (hS : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m)
    (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hTS : ∀ p ∈ T, p ∉ FinitePlace.modulusSupport m)
    (hMnot : ∀ p ∈ T, (M : 𝓞 K) ∉ p.asIdeal) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 K)),
      FinitePlace.modulusSupport m ⊆ S' ∧
      (∀ v : HeightOneSpectrum (𝓞 K), (M : 𝓞 K) ∈ v.asIdeal → v ∈ S') ∧
      (∀ p ∈ T, p ∉ S') ∧
      FinitePlace.ramifiedSet K (CyclotomicField M L) ⊆ S' := by
  classical
  let S' := FinitePlace.modulusSupport m ∪
    FinitePlace.modulusSupport (Ideal.span {(M : 𝓞 K)})
  have hSS' : FinitePlace.modulusSupport m ⊆ S' := Finset.subset_union_left
  have hspan : Ideal.span {(M : 𝓞 K)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast NeZero.ne M)
  have hMS (v : HeightOneSpectrum (𝓞 K)) (hv : (M : 𝓞 K) ∈ v.asIdeal) : v ∈ S' := by
    apply Finset.mem_union_right
    exact FinitePlace.mem_modulusSupport_of_le hspan
      ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hv)
  have hTout (p : HeightOneSpectrum (𝓞 K)) (hp : p ∈ T) : p ∉ S' := by
    intro hp'
    rcases Finset.mem_union.mp hp' with hs | hm
    · exact hTS p hp hs
    · have hle : Ideal.span {(M : 𝓞 K)} ≤ p.asIdeal :=
        (FinitePlace.mem_modulusSupport_iff_le hspan).mp hm
      exact hMnot p hp ((Ideal.span_singleton_le_iff_mem p.asIdeal).mp hle)
  refine ⟨S', hSS', hMS, hTout, ?_⟩
  apply (FinitePlace.ramifiedSet_subset_iff S').mpr
  intro w hw
  apply IsCyclotomicExtension.ramificationIdx_eq_one_of_below
    (K := K) (L := L) (Ω := CyclotomicField M L) (M := M) w
  · apply FinitePlace.ramificationIdx_eq_one_of_ramifiedSet_subset hS
    rw [FinitePlace.below_below]
    intro hv
    exact hw (Finset.mem_union_left _ hv)
  · intro hm
    exact hw (hMS _ hm)
private theorem ofFractionalIdeal_relNorm_mem_of_norm_mem (m : Ideal (𝓞 K))
    (hray : raySubgroup Set.univ m ≤
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range)
    {E : Type*} [Field E] [NumberField E] [Algebra K E]
    {A : (FractionalIdeal (𝓞 E)⁰ E)ˣ}
    (hA : A ∈ FractionalIdeal.primeTo E
      (FinitePlace.placesAbove (K := K) (L := E) (FinitePlace.modulusSupport m)))
    (hNorm : norm (K := K) (L := E) (ofFractionalIdeal A) ∈
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range) :
    ofFractionalIdeal (FractionalIdeal.relNorm K A) ∈
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range := by
  let X := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
    (norm (K := K) (L := L)).range
  have hAS : FractionalIdeal.relNorm K A ∈
      FractionalIdeal.primeTo K (FinitePlace.modulusSupport m) :=
    FractionalIdeal.relNorm_mem_primeTo _ hA
  have hRay := mul_inv_mem_raySubgroup Set.univ m
    (norm_ofFractionalIdeal_mem_congruentSubgroup m hA)
    (ofFractionalIdeal_mem_congruentSubgroup Set.univ m hAS)
    (by rw [toFractionalIdeal_norm, toFractionalIdeal_ofFractionalIdeal,
      toFractionalIdeal_ofFractionalIdeal])
  have hRayX : norm (K := K) (L := E) (ofFractionalIdeal A) *
      (ofFractionalIdeal (FractionalIdeal.relNorm K A))⁻¹ ∈ X :=
    hray hRay
  have h := X.mul_mem (X.inv_mem hRayX) hNorm
  convert h using 1
  simp [mul_inv_rev, mul_comm, mul_left_comm]
section Cyclic
variable [IsAbelianGalois K L]
private def artinKernelAuxSubgroup (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L) (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (X : Subgroup (NumberField.IdeleGroup (𝓞 K) K)) :
    Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  carrier := {I | I ∈ FractionalIdeal.primeTo K S ∧
    ∃ k : ℤ, artinMap L S I = σ ^ k ∧ ofFractionalIdeal (I * b ^ (-k)) ∈ X}
  one_mem' := by
    refine ⟨(FractionalIdeal.primeTo K S).one_mem, 0, ?_, ?_⟩ <;> simp
  mul_mem' := by
    intro I J hI hJ
    obtain ⟨hIS, k, hIk, hIX⟩ := hI
    obtain ⟨hJS, l, hJl, hJX⟩ := hJ
    refine ⟨(FractionalIdeal.primeTo K S).mul_mem hIS hJS, k + l, ?_, ?_⟩
    · rw [map_mul, hIk, hJl, zpow_add]
    · have h := X.mul_mem hIX hJX
      convert h using 1
      simp only [map_mul, map_zpow]
      rw [neg_add, zpow_add]
      ac_rfl
  inv_mem' := by
    intro I hI
    obtain ⟨hIS, k, hIk, hIX⟩ := hI
    refine ⟨(FractionalIdeal.primeTo K S).inv_mem hIS, -k, ?_, ?_⟩
    · rw [map_inv, hIk, zpow_neg]
    · have h := X.inv_mem hIX
      convert h using 1
      simp only [map_mul, map_zpow, map_inv, neg_neg, mul_inv_rev, zpow_neg, inv_inv]
      ac_rfl
variable [IsCyclic (L ≃ₐ[K] L)]
section AuxiliaryPrime
variable {Ω : Type*} [Field Ω] [NumberField Ω] [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower K L Ω] [IsAbelianGalois K Ω]
    {M : ℕ} [NeZero M] {ζ : Ω} (hζ : IsPrimitiveRoot ζ M)
    (m : Ideal (𝓞 K)) (S' : Finset (HeightOneSpectrum (𝓞 K)))
    (hSS' : FinitePlace.modulusSupport m ⊆ S')
    (hΩ : FinitePlace.ramifiedSet K Ω ⊆ S')
    (hMS : ∀ v : HeightOneSpectrum (𝓞 K), (M : 𝓞 K) ∈ v.asIdeal → v ∈ S')
    (hray : raySubgroup Set.univ m ≤
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range)
    (σ : L ≃ₐ[K] L) (hgen : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (b : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (hb : artinMap L S' b = σ)
    (E : IntermediateField K Ω)
    (hE : (IsScalarTower.toAlgHom K L Ω).fieldRange ≤
      E ⊔ IntermediateField.adjoin K {ζ})
    {p : HeightOneSpectrum (𝓞 K)} (hp : p ∉ S')
    (hP : ∀ P : HeightOneSpectrum (𝓞 E), P.asIdeal.LiesOver p.asIdeal →
      P.asIdeal.inertiaDeg (𝓞 K) = 1)
    (B : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (hB : B ∈ FractionalIdeal.primeTo E
      (FinitePlace.placesAbove (K := K) (L := E) S'))
    (hNormB : FractionalIdeal.relNorm K B = b)
include hζ m hSS' hΩ hMS hray hgen hb E hE hp hP B hB hNormB
omit [IsCyclic (L ≃ₐ[K] L)] in
private theorem prime_mem_artinKernelAuxSubgroup :
    primeFractionalIdeal K p ∈ artinKernelAuxSubgroup S' σ b
      (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen (artinMap L S' (primeFractionalIdeal K p)))
  let P := FinitePlace.PrimeAbove.place (L := E) p (Classical.arbitrary _)
  have hPdeg : P.asIdeal.inertiaDeg (𝓞 K) = 1 := hP P inferInstance
  have hPnorm : FractionalIdeal.relNorm K (primeFractionalIdeal E P) =
      primeFractionalIdeal K p := by
    rw [FractionalIdeal.relNorm_primeFractionalIdeal p P, hPdeg, pow_one]
  have hPout : P ∉ FinitePlace.placesAbove (K := K) (L := E) S' := by
    simpa only [FinitePlace.mem_placesAbove, P, FinitePlace.PrimeAbove.below_place] using hp
  let A := primeFractionalIdeal E P * B ^ (-k)
  have hA : A ∈ FractionalIdeal.primeTo E
      (FinitePlace.placesAbove (K := K) (L := E) S') :=
    (FractionalIdeal.primeTo E _).mul_mem (primeFractionalIdeal_mem_primeTo hPout)
      ((FractionalIdeal.primeTo E _).zpow_mem hB (-k))
  have hNormA : FractionalIdeal.relNorm K A = primeFractionalIdeal K p * b ^ (-k) := by
    simp only [A, map_mul, map_zpow, hPnorm, hNormB]
  have hArtA : artinMap L S' (FractionalIdeal.relNorm K A) = 1 := by
    rw [hNormA, map_mul, map_zpow, ← hk, hb]
    simp
  have hNX := norm_ofFractionalIdeal_mem_of_le_sup_adjoin S' hΩ hMS hζ E hE hA hArtA
  have hAS : A ∈ FractionalIdeal.primeTo E
      (FinitePlace.placesAbove (K := K) (L := E) (FinitePlace.modulusSupport m)) :=
    (FractionalIdeal.primeTo_anti (K := E)) (by
      intro w hw
      exact (FinitePlace.mem_placesAbove S' w).2
        (hSS' ((FinitePlace.mem_placesAbove (FinitePlace.modulusSupport m) w).1 hw))) hA
  have hAX := ofFractionalIdeal_relNorm_mem_of_norm_mem m hray hAS hNX
  refine ⟨primeFractionalIdeal_mem_primeTo hp, k, hk.symm, ?_⟩
  rw [← hNormA]
  exact hAX
end AuxiliaryPrime
end Cyclic
variable [IsAbelianGalois K L]
private theorem ofFractionalIdeal_mem_of_auxKernel
    (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : L ≃ₐ[K] L)
    (horder : orderOf σ = Module.finrank K L)
    (b J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (hJ : J ∈ artinKernelAuxSubgroup S σ b
      (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range))
    (hArt : artinMap L S J = 1) :
    ofFractionalIdeal J ∈ NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
      (norm (K := K) (L := L)).range := by
  let X := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
    (norm (K := K) (L := L)).range
  obtain ⟨_, k, hJk, hJX⟩ := hJ
  have hk : (Module.finrank K L : ℤ) ∣ k := by
    rw [← horder]
    exact orderOf_dvd_iff_zpow_eq_one.mpr (hJk.symm.trans hArt)
  have hbnorm : (ofFractionalIdeal b) ^ Module.finrank K L ∈
      (norm (K := K) (L := L)).range :=
    ⟨inclusion (K := K) (L := L) (ofFractionalIdeal b), norm_inclusion _⟩
  have hbn : ofFractionalIdeal (b ^ Module.finrank K L) ∈ X := by
    simpa only [map_pow] using
      (le_sup_right : (norm (K := K) (L := L)).range ≤ X) hbnorm
  obtain ⟨l, hl⟩ := hk
  have hbk : ofFractionalIdeal (b ^ k) ∈ X := by
    rw [hl, zpow_mul, zpow_natCast, map_zpow]
    exact X.zpow_mem hbn l
  have h := X.mul_mem hJX hbk
  convert h using 1
  simp [map_mul, mul_comm, mul_left_comm]
variable [IsCyclic (L ≃ₐ[K] L)]
theorem ofFractionalIdeal_mem_of_artinMap_eq_one (m : Ideal (𝓞 K))
    (hS : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m)
    (hray : raySubgroup Set.univ m ≤
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range)
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : J ∈ FractionalIdeal.primeTo K (FinitePlace.modulusSupport m))
    (hArt : artinMap L (FinitePlace.modulusSupport m) J = 1) :
    ofFractionalIdeal J ∈
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ (norm (K := K) (L := L)).range := by
  classical
  let S := FinitePlace.modulusSupport m
  let X := NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
    (norm (K := K) (L := L)).range
  obtain ⟨T, hTcount, hJclosure⟩ := FractionalIdeal.exists_finset_mem_closure J
  have hTS (p : HeightOneSpectrum (𝓞 K)) (hp : p ∈ T) : p ∉ S := by
    intro hps
    exact hTcount p hp (hJ p hps)
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  obtain ⟨σ, hgen⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  have horder : orderOf σ = Module.finrank K L :=
    (orderOf_eq_card_of_forall_mem_zpowers hgen).trans (IsGalois.card_aut_eq_finrank K L)
  obtain ⟨M, hM, hdiscr, hMnot, t, hind⟩ := exists_auxiliaryModulus (L := L) T hn
  let hNZ : NeZero M := ⟨hM.ne'⟩
  let Ω := CyclotomicField M L
  let ζ : Ω := IsCyclotomicExtension.zeta M L Ω
  have hζ : IsPrimitiveRoot ζ M := IsCyclotomicExtension.zeta_spec M L Ω
  have hdegree : Module.finrank L Ω = M.totient :=
    finrank_of_isCoprime_discr hdiscr
  let hAb : IsAbelianGalois K Ω :=
    isAbelianGalois_of_isCyclotomicExtension (K := K) (L := L) (Ω := Ω) (M := M)
  obtain ⟨S', hSS', hMS, hTout, hΩ⟩ :=
    exists_enlargedSupport (K := K) (L := L) (M := M) m hS T hTS hMnot
  obtain ⟨E, g, hgL, hgfix, hE, hP⟩ := exists_auxiliaryFields hζ
    (bijective_restrictNormal_prod_autToPow hζ hdegree).surjective T
    hMnot t hind σ
  obtain ⟨b, hbS, hbg, hB⟩ :=
    exists_relNorm_eq_of_mem_fixingSubgroup S' hΩ T E g hgfix
  have hbArt : artinMap L S' b = σ := by
    rw [← artinMap_restrictNormal (L := Ω) S' hΩ L b, hbg, hgL]
  let D := artinKernelAuxSubgroup S' σ b X
  have hD : Subgroup.closure (primeFractionalIdeal K '' (T : Set _)) ≤ D := by
    apply (Subgroup.closure_le D).mpr
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨B, hBS, hNormB⟩ := hB p hp
    exact prime_mem_artinKernelAuxSubgroup hζ m S' hSS' hΩ hMS hray σ hgen b hbArt
      (E p) (hE p hp) (hTout p hp) (hP p hp) B hBS hNormB
  have hJD : J ∈ D := hD hJclosure
  have hArt' : artinMap L S' J = 1 :=
    (artinMap_eq_of_mem_primeTo hSS' hJD.1).symm.trans hArt
  exact ofFractionalIdeal_mem_of_auxKernel S' σ horder b J hJD hArt'
theorem mem_principal_sup_range_norm_of_artinMap_eq_one (m : Ideal (𝓞 K))
    (hS : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m)
    (hray : raySubgroup Set.univ m ≤
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range)
    {y : NumberField.IdeleGroup (𝓞 K) K} (hy : y ∈ congruentSubgroup Set.univ m)
    (hArt : artinMap L (FinitePlace.modulusSupport m) (toFractionalIdeal y) = 1) :
    y ∈ NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔ (norm (K := K) (L := L)).range := by
  let J := toFractionalIdeal y
  have hJ : J ∈ FractionalIdeal.primeTo K (FinitePlace.modulusSupport m) :=
    toFractionalIdeal_mem_primeTo Set.univ m hy
  have hray' : y * (ofFractionalIdeal J)⁻¹ ∈ raySubgroup Set.univ m :=
    mul_inv_mem_raySubgroup Set.univ m hy (ofFractionalIdeal_mem_congruentSubgroup Set.univ m hJ)
      (toFractionalIdeal_ofFractionalIdeal J).symm
  have hnorm := hray hray'
  simpa using Subgroup.mul_mem _ hnorm
    (ofFractionalIdeal_mem_of_artinMap_eq_one m hS hray hJ hArt)
theorem artinMap_toPrincipalIdeal_eq_one (m : Ideal (𝓞 K))
    (hS : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m)
    (hray : raySubgroup Set.univ m ≤
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (norm (K := K) (L := L)).range)
    (a : Kˣ) (ha : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈ congruentSubgroup Set.univ m) :
    artinMap L (FinitePlace.modulusSupport m) (toPrincipalIdeal (𝓞 K) K a) = 1 :=
  artinMap_toPrincipalIdeal_eq_one_of_le m hS
    (fun _ hy hArt ↦ mem_principal_sup_range_norm_of_artinMap_eq_one m hS hray hy hArt) a ha
end SIC.IdeleGroup
end
end

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (L) in
structure IsReciprocityModulus [IsAbelianGalois K L] (m : Ideal (𝓞 K)) : Prop where
  ne_bot : m ≠ ⊥
  unramified : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m
  artinMap_eq_one : ∀ a : Kˣ,
    NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈ IdeleGroup.congruentSubgroup Set.univ m →
      artinMap L (FinitePlace.modulusSupport m) (toPrincipalIdeal (𝓞 K) K a) = 1
theorem IsReciprocityModulus.of_isCyclic [IsAbelianGalois K L] [IsCyclic (L ≃ₐ[K] L)]
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (hS : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport m)
    (hray : IdeleGroup.raySubgroup Set.univ m ≤
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K ⊔
        (IdeleGroup.norm (K := K) (L := L)).range) :
    IsReciprocityModulus L m := by
  exact ⟨hm, hS, fun a ha ↦ IdeleGroup.artinMap_toPrincipalIdeal_eq_one m hS hray a ha⟩
theorem IsReciprocityModulus.of_tower [IsAbelianGalois K L] (E : Type*) [Field E]
    [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L] [IsAbelianGalois K E]
    {m : Ideal (𝓞 K)} (h : IsReciprocityModulus L m) : IsReciprocityModulus E m := by
  refine ⟨h.ne_bot, ?_, ?_⟩
  · exact FinitePlace.ramificationIdx_below_eq_one (FinitePlace.modulusSupport m)
      h.unramified
  · intro a ha
    rw [← artinMap_restrictNormal (FinitePlace.modulusSupport m) h.unramified E]
    rw [h.artinMap_eq_one a ha]
    exact map_one (AlgEquiv.restrictNormalHom E)
private theorem exists_common_cyclic_ray_modulus [IsAbelianGalois K L] :
    ∃ m : Ideal (𝓞 K), m ≠ ⊥ ∧
      FinitePlace.modulusSupport m = FinitePlace.ramifiedSet K L ∧
      ∀ E : IntermediateField K L, IsCyclic (E ≃ₐ[K] E) →
        IdeleGroup.raySubgroup Set.univ m ≤ (IdeleGroup.norm (K := K) (L := E)).range := by
  classical
  let S := FinitePlace.ramifiedSet K L
  have hfinite : Finite (IntermediateField K L) :=
    Finite.of_equiv _ (IsGalois.intermediateFieldEquivSubgroup (F := K) (E := L)).symm.toEquiv
  let C := {E : IntermediateField K L // IsCyclic (E ≃ₐ[K] E)}
  have : Fintype C := Fintype.ofFinite C
  have hcyclic : ∀ E : C, ∃ m : Ideal (𝓞 K), m ≠ ⊥ ∧
      IdeleGroup.raySubgroup Set.univ m ≤ (IdeleGroup.norm (K := K) (L := E.1)).range ∧
      FinitePlace.modulusSupport m ⊆ S := by
    intro E
    have hE : IsCyclic (E.1 ≃ₐ[K] E.1) := E.2
    obtain ⟨m, hm, _, hray, hsupport⟩ :=
      IdeleGroup.exists_raySubgroup_le_range_norm (K := K) (L := E.1) ∅
    have hsupport' : FinitePlace.modulusSupport m ⊆ FinitePlace.ramifiedSet K E.1 := by
      simpa only [Finset.empty_union] using hsupport
    exact ⟨m, hm, hray, hsupport'.trans
      (FinitePlace.ramifiedSet_subset_ramifiedSet K E.1 L)⟩
  choose m hm hray hsupport using hcyclic
  let m₀ : Ideal (𝓞 K) := ∏ v ∈ S, v.asIdeal
  have hm₀ : m₀ ≠ ⊥ := FinitePlace.prod_asIdeal_ne_bot S
  let M : Ideal (𝓞 K) := m₀ * ∏ E : C, m E
  have hprod : (∏ E : C, m E) ≠ ⊥ := by
    change (∏ E : C, m E) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr (fun E _ ↦ hm E)
  have hM : M ≠ ⊥ := mul_ne_zero hm₀ hprod
  have hprodSupport : FinitePlace.modulusSupport (∏ E : C, m E) ⊆ S := by
    rw [FinitePlace.modulusSupport_prod Finset.univ m (fun E _ ↦ hm E)]
    exact Finset.biUnion_subset.mpr (fun E _ ↦ hsupport E)
  have hMS : FinitePlace.modulusSupport M = S := by
    change FinitePlace.modulusSupport (m₀ * ∏ E : C, m E) = S
    rw [mul_comm, show m₀ = ∏ v ∈ S, v.asIdeal from rfl,
      FinitePlace.modulusSupport_mul_prod_asIdeal hprod S]
    exact Finset.union_eq_right.mpr hprodSupport
  refine ⟨M, hM, hMS, ?_⟩
  intro E hE
  let E' : C := ⟨E, hE⟩
  have hle : M ≤ m E' :=
    Ideal.mul_le_right.trans (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ E')))
  exact (IdeleGroup.raySubgroup_mono Set.univ hM hle).trans (hray E')
theorem exists_isReciprocityModulus [IsAbelianGalois K L] :
    ∃ m : Ideal (𝓞 K), IsReciprocityModulus L m ∧
      FinitePlace.modulusSupport m = FinitePlace.ramifiedSet K L := by
  obtain ⟨M, hM, hMS, hray⟩ := exists_common_cyclic_ray_modulus (K := K) (L := L)
  have hUnram : FinitePlace.ramifiedSet K L ⊆ FinitePlace.modulusSupport M := by
    rw [hMS]
  refine ⟨M, ⟨hM, hUnram, ?_⟩, hMS⟩
  intro a ha
  apply IsAbelianGalois.eq_one_of_forall_isCyclic
  intro E hE
  have hEunram : FinitePlace.ramifiedSet K E ⊆ FinitePlace.modulusSupport M := by
    rw [hMS]
    exact FinitePlace.ramifiedSet_subset_ramifiedSet K E L
  have hcyclic : IsCyclic (E ≃ₐ[K] E) := hE
  have hrecE : IsReciprocityModulus E M :=
    IsReciprocityModulus.of_isCyclic hM hEunram ((hray E hE).trans le_sup_right)
  rw [artinMap_restrictNormal (FinitePlace.modulusSupport M) hUnram E]
  exact hrecE.artinMap_eq_one a ha
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
private def artinOfModulus [IsAbelianGalois K L] (m : Ideal (𝓞 K))
    (hm : IsReciprocityModulus L m) :
    NumberField.IdeleClassGroup (𝓞 K) K →* (L ≃ₐ[K] L) := by
  let H := IdeleGroup.congruentSubgroup Set.univ m
  let π : H →* NumberField.IdeleClassGroup (𝓞 K) K :=
    (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)).comp H.subtype
  let φ : H →* (L ≃ₐ[K] L) :=
    (artinMap L (FinitePlace.modulusSupport m)).comp
      ((IdeleGroup.toFractionalIdeal (K := K)).comp H.subtype)
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨y, hy, hclass⟩ := IdeleGroup.exists_mem_congruentSubgroup_mk_eq Set.univ m x
    exact ⟨⟨y, hy⟩, hclass⟩
  have hker : π.ker ≤ φ.ker := by
    intro y hy
    have hp : (y : NumberField.IdeleGroup (𝓞 K) K) ∈
        NumberField.IdeleGroup.principalSubgroup (𝓞 K) K :=
      (QuotientGroup.eq_one_iff _).mp hy
    obtain ⟨a, ha⟩ := hp
    have haH : NumberField.IdeleGroup.unitEmbedding (𝓞 K) K a ∈ H := by
      rw [ha]
      exact y.property
    change artinMap L (FinitePlace.modulusSupport m)
      (IdeleGroup.toFractionalIdeal (y : NumberField.IdeleGroup (𝓞 K) K)) = 1
    rw [← ha, IdeleGroup.toFractionalIdeal_unitEmbedding]
    exact hm.artinMap_eq_one a haH
  exact π.liftOfSurjective hπ ⟨φ, hker⟩
private theorem artinOfModulus_mk [IsAbelianGalois K L] (m : Ideal (𝓞 K))
    (hm : IsReciprocityModulus L m) {y : NumberField.IdeleGroup (𝓞 K) K}
    (hy : y ∈ IdeleGroup.congruentSubgroup Set.univ m) :
    artinOfModulus m hm (y : NumberField.IdeleClassGroup (𝓞 K) K) =
      artinMap L (FinitePlace.modulusSupport m) (IdeleGroup.toFractionalIdeal y) := by
  unfold artinOfModulus
  change (((QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)).comp
      (IdeleGroup.congruentSubgroup Set.univ m).subtype).liftOfSurjective _ ⟨_, _⟩)
      (((QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K)).comp
        (IdeleGroup.congruentSubgroup Set.univ m).subtype) ⟨y, hy⟩) = _
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
private theorem artinOfModulus_eq [IsAbelianGalois K L]
    (m : Ideal (𝓞 K)) (hm : IsReciprocityModulus L m)
    (m' : Ideal (𝓞 K)) (hm' : IsReciprocityModulus L m') :
    artinOfModulus m hm = artinOfModulus m' hm' := by
  let M := m * m'
  have hM : M ≠ ⊥ := by
    change m * m' ≠ ⊥
    rw [ne_eq, Ideal.mul_eq_bot, not_or]
    exact ⟨hm.ne_bot, hm'.ne_bot⟩
  have hMm : M ≤ m := Ideal.mul_le_left
  have hMm' : M ≤ m' := Ideal.mul_le_right
  have hSm : FinitePlace.modulusSupport m ⊆ FinitePlace.modulusSupport M :=
    FinitePlace.modulusSupport_subset_of_le hM hMm
  have hSm' : FinitePlace.modulusSupport m' ⊆ FinitePlace.modulusSupport M :=
    FinitePlace.modulusSupport_subset_of_le hM hMm'
  apply MonoidHom.ext
  intro x
  obtain ⟨z, hz, hclass⟩ := IdeleGroup.exists_mem_congruentSubgroup_mk_eq Set.univ M x
  have hz_m : z ∈ IdeleGroup.congruentSubgroup Set.univ m :=
    IdeleGroup.congruentSubgroup_mono Set.univ hM hMm hz
  have hz_m' : z ∈ IdeleGroup.congruentSubgroup Set.univ m' :=
    IdeleGroup.congruentSubgroup_mono Set.univ hM hMm' hz
  rw [← hclass, artinOfModulus_mk m hm hz_m,
    artinOfModulus_mk m' hm' hz_m']
  have hprime := IdeleGroup.toFractionalIdeal_mem_primeTo Set.univ M hz
  exact (artinMap_eq_of_mem_primeTo (L := L) hSm hprime).trans
    (artinMap_eq_of_mem_primeTo (L := L) hSm' hprime).symm
variable (L) in
def globalArtin [IsAbelianGalois K L] :
    NumberField.IdeleClassGroup (𝓞 K) K →* (L ≃ₐ[K] L) := by
  let m := Classical.choose (exists_isReciprocityModulus (K := K) (L := L))
  exact artinOfModulus m (Classical.choose_spec
    (exists_isReciprocityModulus (K := K) (L := L))).1
theorem globalArtin_mk [IsAbelianGalois K L] {m : Ideal (𝓞 K)} (hm : IsReciprocityModulus L m)
    {y : NumberField.IdeleGroup (𝓞 K) K} (hy : y ∈ IdeleGroup.congruentSubgroup Set.univ m) :
    globalArtin L (y : NumberField.IdeleClassGroup (𝓞 K) K) =
      artinMap L (FinitePlace.modulusSupport m) (IdeleGroup.toFractionalIdeal y) := by
  let m₀ := Classical.choose (exists_isReciprocityModulus (K := K) (L := L))
  let hm₀ : IsReciprocityModulus L m₀ := (Classical.choose_spec
    (exists_isReciprocityModulus (K := K) (L := L))).1
  change artinOfModulus m₀ hm₀ (y : NumberField.IdeleClassGroup (𝓞 K) K) = _
  rw [artinOfModulus_eq m₀ hm₀ m hm]
  exact artinOfModulus_mk m hm hy
theorem globalArtin_surjective [IsAbelianGalois K L] :
    Function.Surjective (globalArtin (K := K) L) := by
  obtain ⟨m, hm, _⟩ := exists_isReciprocityModulus (K := K) (L := L)
  intro g
  obtain ⟨y, hy, hgy⟩ := IdeleGroup.exists_mem_congruentSubgroup_artinMap_eq
    m hm.unramified g
  exact ⟨(y : NumberField.IdeleClassGroup (𝓞 K) K),
    (globalArtin_mk hm hy).trans hgy⟩
theorem globalArtin_norm [IsAbelianGalois K L] (x : NumberField.IdeleClassGroup (𝓞 L) L) :
    globalArtin L (IdeleClassGroup.norm (K := K) (L := L) x) = 1 := by
  obtain ⟨m, hm, _⟩ := exists_isReciprocityModulus (K := K) (L := L)
  induction x using QuotientGroup.induction_on with
  | _ z =>
    obtain ⟨b, hb⟩ := IdeleGroup.exists_norm_mul_mem_congruentSubgroup
      (K := K) (L := L) m z
    let t := NumberField.IdeleGroup.unitEmbedding (𝓞 L) L b * z
    have ht : (t : NumberField.IdeleClassGroup (𝓞 L) L) =
        (z : NumberField.IdeleClassGroup (𝓞 L) L) :=
      IdeleClassGroup.mk_unitEmbedding_mul b z
    rw [← ht, IdeleClassGroup.norm_mk,
      globalArtin_mk hm hb]
    exact IdeleGroup.artinMap_toFractionalIdeal_norm
      (FinitePlace.modulusSupport m) hm.unramified t
private theorem index_ker_globalArtin [IsAbelianGalois K L] :
    (globalArtin (K := K) L).ker.index = Module.finrank K L := by
  rw [Subgroup.index_ker]
  have hrange : (globalArtin (K := K) L).range = ⊤ :=
    MonoidHom.range_eq_top.mpr (globalArtin_surjective (K := K) (L := L))
  rw [hrange, Subgroup.card_top]
  exact IsGalois.card_aut_eq_finrank K L
theorem ker_globalArtin [IsAbelianGalois K L] :
    (globalArtin L).ker = (IdeleClassGroup.norm (K := K) (L := L)).range := by
  let A := (globalArtin (K := K) L).ker
  let N := (IdeleClassGroup.norm (K := K) (L := L)).range
  have hNA : N ≤ A := by
    rintro x ⟨z, rfl⟩
    exact globalArtin_norm (K := K) (L := L) z
  have hA : A.index = Module.finrank K L := index_ker_globalArtin
  have hN : N.index ∣ Module.finrank K L := by
    change (IdeleClassGroup.norm (K := K) (L := L)).range.index ∣ _
    rw [Subgroup.index_eq_card]
    exact IdeleClassGroup.secondInequality_of_isAbelianGalois (K := K) (L := L)
  have hindex : N.index = A.index :=
    Nat.dvd_antisymm (hA ▸ hN) (Subgroup.index_dvd_of_le hNA)
  exact (SIC.Subgroup.eq_of_le_of_index_eq N A hNA hindex
    (hA.symm ▸ ne_of_gt Module.finrank_pos)).symm
theorem IdeleClassGroup.index_range_norm [IsAbelianGalois K L] :
    (IdeleClassGroup.norm (K := K) (L := L)).range.index = Module.finrank K L := by
  rw [← ker_globalArtin (K := K) (L := L)]
  exact index_ker_globalArtin
theorem IdeleClassGroup.pow_mem_range_norm [IsAbelianGalois K L] {n : ℕ}
    (h : ∀ σ : L ≃ₐ[K] L, σ ^ n = 1) (x : NumberField.IdeleClassGroup (𝓞 K) K) :
    x ^ n ∈ (IdeleClassGroup.norm (K := K) (L := L)).range := by
  rw [← ker_globalArtin (K := K) (L := L), MonoidHom.mem_ker, map_pow, h]
theorem globalArtin_ofAdicCompletion [IsAbelianGalois K L] (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ FinitePlace.ramifiedSet K L) (x : (v.adicCompletion K)ˣ)
    (hx : Valued.v (x : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    globalArtin L (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) =
      frobeniusAt L v := by
  obtain ⟨m, hm, hS⟩ := exists_isReciprocityModulus (K := K) (L := L)
  let y := NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v x
  have hy : y ∈ IdeleGroup.congruentSubgroup Set.univ m := by
    apply (IdeleGroup.mem_congruentSubgroup_univ_iff m y).mpr
    constructor
    · intro w hw
      rw [IdeleGroup.infiniteComponent_ofAdicCompletion]
      simp
    · intro w hw
      have hwne : w ≠ v := by
        intro heq
        subst w
        exact hv (hS ▸ (FinitePlace.mem_modulusSupport.mpr hw))
      rw [IdeleGroup.finiteComponent_ofAdicCompletion_of_ne K v w hwne x]
      exact one_mem _
  have hideal : IdeleGroup.toFractionalIdeal y = primeFractionalIdeal K v := by
    apply Units.ext
    exact IdeleGroup.coe_toFractionalIdeal_ofAdicCompletion_uniformizer v x hx
  rw [NumberField.IdeleClassGroup.ofAdicCompletion_apply]
  rw [globalArtin_mk hm hy, hideal]
  exact artinMap_primeFractionalIdeal_of_notMem (L := L) (hS ▸ hv)
theorem globalArtin_restrictNormal [IsAbelianGalois K L] (E : Type*) [Field E] [NumberField E]
    [Algebra K E] [Algebra E L] [IsScalarTower K E L] [IsAbelianGalois K E]
    (x : NumberField.IdeleClassGroup (𝓞 K) K) :
    (globalArtin L x).restrictNormal E = globalArtin E x := by
  obtain ⟨m, hm, _⟩ := exists_isReciprocityModulus (K := K) (L := L)
  obtain ⟨z, hz, hclass⟩ := IdeleGroup.exists_mem_congruentSubgroup_mk_eq Set.univ m x
  rw [← hclass, globalArtin_mk hm hz,
    globalArtin_mk (hm.of_tower E) hz]
  exact artinMap_restrictNormal (FinitePlace.modulusSupport m) hm.unramified E
    (IdeleGroup.toFractionalIdeal z)
private theorem restrictScalars_globalArtin_of_congruent [IsAbelianGalois K L]
    (E : IntermediateField K L) {m : Ideal (𝓞 K)} (hm : IsReciprocityModulus L m)
    {m' M : Ideal (𝓞 E)} (hm' : IsReciprocityModulus L m')
    (hM0 : M ≠ ⊥) (hMm' : M ≤ m')
    (hT : FinitePlace.placesAbove (K := K) (L := E) (FinitePlace.modulusSupport m) ⊆
      FinitePlace.modulusSupport M)
    {y : NumberField.IdeleGroup (𝓞 E) E} (hy : y ∈ IdeleGroup.congruentSubgroup Set.univ M)
    (hynorm : IdeleGroup.norm (K := K) (L := E) y ∈ IdeleGroup.congruentSubgroup Set.univ m) :
    (globalArtin (K := E) L (y : NumberField.IdeleClassGroup (𝓞 E) E)).restrictScalars K =
      globalArtin L (IdeleClassGroup.norm (K := K) (L := E) y) := by
  have hy' := IdeleGroup.congruentSubgroup_mono Set.univ hM0 hMm' hy
  have hJ := IdeleGroup.toFractionalIdeal_mem_primeTo Set.univ M hy
  have hS' := FinitePlace.modulusSupport_subset_of_le hM0 hMm'
  rw [IdeleClassGroup.norm_mk, globalArtin_mk hm' hy', globalArtin_mk hm hynorm]
  calc
    (artinMap L (FinitePlace.modulusSupport m')
        (IdeleGroup.toFractionalIdeal y)).restrictScalars K =
      (artinMap L (FinitePlace.placesAbove (K := K) (L := E)
        (FinitePlace.modulusSupport m)) (IdeleGroup.toFractionalIdeal y)).restrictScalars K := by
        exact congrArg (fun σ : L ≃ₐ[E] L ↦ σ.restrictScalars K) <|
          (artinMap_eq_of_mem_primeTo (L := L) hS' hJ).trans
            (artinMap_eq_of_mem_primeTo (L := L) hT hJ).symm
    _ = artinMap L (FinitePlace.modulusSupport m)
        (FractionalIdeal.relNorm K (IdeleGroup.toFractionalIdeal y)) :=
      artinMap_restrictScalars _ hm.unramified E _
    _ = artinMap L (FinitePlace.modulusSupport m)
        (IdeleGroup.toFractionalIdeal (IdeleGroup.norm (K := K) (L := E) y)) := by
          rw [IdeleGroup.toFractionalIdeal_norm]
theorem restrictScalars_globalArtin [IsAbelianGalois K L] (E : IntermediateField K L)
    (x : NumberField.IdeleClassGroup (𝓞 E) E) :
    (globalArtin (K := E) L x).restrictScalars K =
      globalArtin L (IdeleClassGroup.norm (K := K) (L := E) x) := by
  classical
  obtain ⟨m, hm, _⟩ := exists_isReciprocityModulus (K := K) (L := L)
  obtain ⟨m', hm', _⟩ := exists_isReciprocityModulus (K := E) (L := L)
  let S := FinitePlace.modulusSupport m
  let T := FinitePlace.placesAbove (K := K) (L := E) S
  let P : Ideal (𝓞 E) := ∏ w ∈ T, w.asIdeal
  let M := m' * P
  have hP0 : P ≠ ⊥ := FinitePlace.prod_asIdeal_ne_bot T
  have hM0 : M ≠ ⊥ := mul_ne_zero hm'.ne_bot hP0
  have hT : T ⊆ FinitePlace.modulusSupport M := by
    change T ⊆ FinitePlace.modulusSupport (m' * P)
    rw [FinitePlace.modulusSupport_mul_prod_asIdeal hm'.ne_bot T]
    exact Finset.subset_union_right
  induction x using QuotientGroup.induction_on with
  | _ z =>
    obtain ⟨b, hyM, hynorm⟩ :=
      IdeleGroup.exists_mul_mem_congruentSubgroup_norm_mem m M z
    let y := NumberField.IdeleGroup.unitEmbedding (𝓞 E) E b * z
    have hclass : (y : NumberField.IdeleClassGroup (𝓞 E) E) =
        (z : NumberField.IdeleClassGroup (𝓞 E) E) :=
      IdeleClassGroup.mk_unitEmbedding_mul b z
    rw [← hclass]
    exact restrictScalars_globalArtin_of_congruent E hm hm' hM0 Ideal.mul_le_left
      hT hyM hynorm
end SIC
end
end

section
noncomputable section
open IsDedekindDomain NumberField
open scoped nonZeroDivisors
namespace SIC
variable {F E L : Type*} [Field F] [Field E] [Field L] [NumberField E] [NumberField L]
  [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L] [Normal F E]
  [IsAbelianGalois E L]
theorem frobeniusAt_mapEquiv (τ : L ≃ₐ[F] L) {v : HeightOneSpectrum (𝓞 E)}
    (hv : ∀ w : HeightOneSpectrum (𝓞 L), FinitePlace.below (K := E) w = v →
      w.asIdeal.ramificationIdx (𝓞 E) = 1) :
    (frobeniusAt L (FinitePlace.mapEquiv (τ.restrictNormal E).toRingEquiv v)).restrictScalars F =
      τ * (frobeniusAt L v).restrictScalars F * τ⁻¹ := by
  let σ := τ.restrictNormal E
  let w := FinitePlace.PrimeAbove.place (L := L) v (Classical.arbitrary _)
  let w' := FinitePlace.mapEquiv τ.toRingEquiv w
  have hF : IsFrobeniusAt E L (conjugateOver τ (frobeniusAt L v))
      (FinitePlace.mapEquiv σ.toRingEquiv v).asIdeal w'.asIdeal := by
    simpa only [w', σ, FinitePlace.mapEquiv_asIdeal] using
      (isFrobeniusAt_frobeniusAt v w.asIdeal).map_restrictNormal τ
  have hwram : w'.asIdeal.ramificationIdx (𝓞 E) = 1 := by
    rw [show w' = FinitePlace.mapEquiv τ.toRingEquiv w from rfl,
      FinitePlace.ramificationIdx_mapEquiv]
    exact hv w (FinitePlace.PrimeAbove.below_place v (Classical.arbitrary _))
  have hEq := hF.eq_frobeniusAt hwram
  exact (congrArg (fun g : L ≃ₐ[E] L => g.restrictScalars F) hEq).symm.trans
    (conjugateOver_restrictScalars τ (frobeniusAt L v))
theorem artinMap_congr (τ : L ≃ₐ[F] L) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (hS : FinitePlace.ramifiedSet E L ⊆ S)
    (hσS : ∀ v, FinitePlace.mapEquiv (τ.restrictNormal E).toRingEquiv v ∈ S ↔ v ∈ S)
    (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    (artinMap L S (FractionalIdeal.congr (τ.restrictNormal E).toRingEquiv J)).restrictScalars F =
      τ * (artinMap L S J).restrictScalars F * τ⁻¹ := by
  have hhom :
      (AlgEquiv.restrictScalarsHom F).comp
          ((artinMap L S).comp (FractionalIdeal.congr (τ.restrictNormal E).toRingEquiv)) =
        (MulAut.conj τ).toMonoidHom.comp
          ((AlgEquiv.restrictScalarsHom F).comp (artinMap L S)) := by
    apply FractionalIdeal.monoidHom_ext
    intro v
    change (artinMap L S
      (FractionalIdeal.congr (τ.restrictNormal E).toRingEquiv
        (primeFractionalIdeal E v))).restrictScalars F =
      τ * (artinMap L S (primeFractionalIdeal E v)).restrictScalars F * τ⁻¹
    rw [FractionalIdeal.congr_primeFractionalIdeal]
    by_cases hv : v ∈ S
    · have hv' := (hσS v).mpr hv
      rw [artinMap_primeFractionalIdeal_of_mem hv',
        artinMap_primeFractionalIdeal_of_mem hv]
      have hone : (1 : L ≃ₐ[E] L).restrictScalars F = 1 :=
        (AlgEquiv.restrictScalarsHom F : (L ≃ₐ[E] L) →* (L ≃ₐ[F] L)).map_one
      rw [hone, mul_one, mul_inv_cancel]
    · have hv' : FinitePlace.mapEquiv (τ.restrictNormal E).toRingEquiv v ∉ S :=
        fun h => hv ((hσS v).mp h)
      rw [artinMap_primeFractionalIdeal_of_notMem hv',
        artinMap_primeFractionalIdeal_of_notMem hv]
      exact frobeniusAt_mapEquiv τ (fun w hw =>
        FinitePlace.ramificationIdx_eq_one_of_ramifiedSet_subset hS w (hw ▸ hv))
  exact congrArg (fun f : (FractionalIdeal (𝓞 E)⁰ E)ˣ →* (L ≃ₐ[F] L) => f J) hhom
theorem globalArtin_restrictNormal_smul (τ : L ≃ₐ[F] L)
    (x : NumberField.IdeleClassGroup (𝓞 E) E) :
    (globalArtin L (τ.restrictNormal E • x)).restrictScalars F =
      τ * (globalArtin L x).restrictScalars F * τ⁻¹ := by
  let σ := τ.restrictNormal E
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  obtain ⟨m₁, hm₁, hS⟩ := exists_isReciprocityModulus (K := E) (L := L)
  let m := m₁ * m₁.comap e
  have hcomap : m₁.comap e ≠ ⊥ := by
    rw [← Ideal.map_symm e]
    exact (Ideal.map_eq_bot_iff_of_injective e.symm.injective).not.mpr hm₁.ne_bot
  have hm : m ≠ ⊥ := by
    change m₁ * m₁.comap e ≠ ⊥
    rw [ne_eq, Ideal.mul_eq_bot, not_or]
    exact ⟨hm₁.ne_bot, hcomap⟩
  have hmle : m ≤ m₁ := Ideal.mul_le_left
  have hmap : m.map e = m₁.map e * m₁ := by
    change (m₁ * m₁.comap e).map e = m₁.map e * m₁
    have hback : (m₁.comap e).comap e.symm = m₁ := by
      exact Ideal.comap_of_equiv e.symm
    rw [Ideal.map_mul,
      show (m₁.comap e).map e = (m₁.comap e).comap e.symm from
        Ideal.map_comap_of_equiv e,
      hback]
  have hmaple : m.map e ≤ m₁ := by rw [hmap]; exact Ideal.mul_le_right
  have hmapbot : m.map e ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr hm
  obtain ⟨y, hy, hclass⟩ := IdeleGroup.exists_mem_congruentSubgroup_mk_eq Set.univ m x
  have hy₁ : y ∈ IdeleGroup.congruentSubgroup Set.univ m₁ :=
    IdeleGroup.congruentSubgroup_mono Set.univ hm hmle hy
  have hyσ : σ • y ∈ IdeleGroup.congruentSubgroup Set.univ m₁ := by
    rw [IdeleGroup.smul_def]
    have hcongr : IdeleGroup.congr σ.toRingEquiv y ∈
        IdeleGroup.congruentSubgroup Set.univ (m.map e) := by
      simpa only [Set.image_univ, Equiv.range_eq_univ] using
        IdeleGroup.congr_mem_congruentSubgroup σ.toRingEquiv Set.univ hy
    exact IdeleGroup.congruentSubgroup_mono Set.univ hmapbot hmaple
      hcongr
  rw [← hclass, IdeleClassGroup.smul_mk, globalArtin_mk hm₁ hyσ,
    globalArtin_mk hm₁ hy₁, IdeleGroup.smul_def,
    IdeleGroup.toFractionalIdeal_congr]
  apply artinMap_congr τ (FinitePlace.modulusSupport m₁) hm₁.unramified
  · intro v
    rw [hS]
    exact FinitePlace.mapEquiv_mem_ramifiedSet_iff τ v
end SIC
end
end
